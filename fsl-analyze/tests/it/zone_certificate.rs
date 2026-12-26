// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-245 (TC-700, TC-1197): the core's check of EN-6's zone certificates,
//! `fsl_replay::check_zone_certificate`, over the timed fixtures of
//! `crate::zone_search`, and FR-235-AC-2's settlement through it.
//!
//! The certificates are the zone search's own; each tampering edits one
//! part of a valid certificate.

pub(crate) mod admission;
mod false_claim_tests;
mod mutation_tests;
mod terminal_classification;

use filament_exact::Cancel;
use fsl_analyze::zone_check::{ZoneCheckLimits, ZoneCheckOutcome};
use fsl_eval::simulation::model::TimedSystem;
use fsl_replay::settle::zone_check::{settle_zone_check, ZoneItem};
use fsl_replay::{
    CertificateCheckLimits, CertificateLocus, CertificateMember, CertificateRejection,
    CertificateRule, DivergentTarget, IncompleteCause, InconclusiveCause, ItemIdentity,
    ModelCheckLimit, ProofBasis, TerminalValue, Zone, ZoneCertificateRefusal,
    ZoneCertificateVerdict,
};
use fsl_replay_base::test_support::prelude::*;
use fsl_route::deadlock::{ItemObligation, ObligationKind};
use ix_trace_rs::trace;

use crate::certificate_rejection_support::{state_locus, written_cause};
use crate::component_certificate::assert_written_rejection;
use crate::provider_schema_support::{assert_valid, provider_definition};
use crate::timed_world::{document, family_world, world, World, DENSE};
use crate::timed_zone_checker::copy_certificate;
use crate::zone_replay::{fault, lock_resetting};
use crate::zone_search::{
    check, claim, deadlock, lock, proved, quiet, rpc, Certificate, Outcome, INFINITE, SUBJECT,
};

#[allow(
    dead_code,
    reason = "the fixtures are shared by split integration test binaries that each use part of them"
)]
#[path = "../support/zone_certificate_fixtures.rs"]
mod zone_certificate_fixtures;
pub(crate) use zone_certificate_fixtures::{
    assert_verdict, claim_within, node, rejected, summary, verdict, verdict_within,
};

mod forged_obligation;

fn fixture_zone_result<T>(result: Result<T, fsl_replay::ZoneError>, context: &str) -> T {
    match result {
        Ok(value) => value,
        Err(fsl_replay::ZoneError::Stopped(stop)) => std::panic::panic_any(stop),
        Err(error) => panic!("{context}: {error:?}"),
    }
}

/// `NoLateReply` over `Rpc` with `T = 4 ms`, proved, with its certificate.
fn no_late_reply() -> (crate::timed_world::World, Certificate) {
    let world = rpc(4);
    let certificate = proved(claim(&world, ZoneCheckLimits::default(), &Cancel::new()));
    (world, certificate)
}

/// FR-245 rejects the liveness-only `non_zeno` member on a safety
/// certificate at that member.
#[trace("TC-3021", "FR-245-AC-10")]
#[test]
fn a_safety_certificate_rejects_an_unexpected_non_zeno_member() {
    let (world, mut certificate) = no_late_reply();
    certificate.non_zeno = Some(fsl_replay::NonZeno::Assumed);
    assert_verdict(
        &(verdict(&world, &certificate)),
        &(rejected(
            CertificateRule::NonZenoMismatch,
            CertificateLocus::NonZenoMember,
        )),
    );
}

/// `forged` with node `target`'s zone rebuilt with its first finite bound
/// lowered by 1000, stored as given and so not its own closure.
fn with_unclosed_zone(certificate: &Certificate, target: usize) -> Certificate {
    let mut forged = copy_certificate(certificate);
    let zone = crate::timed_zone_checker::zone_of(&forged.nodes[target].zone);
    let root = crate::route::TestRoot::new();
    let ctx = root.exec();
    let dim = zone.dim();
    let mut bounds = Vec::new();
    let mut lowered = false;
    for i in 0..dim {
        for j in 0..dim {
            let bound = fixture_zone_result(zone.bound(i, j, &ctx), "a cell inside the zone");
            bounds.push(bound.map(|(value, strict)| {
                if lowered {
                    (value, strict)
                } else {
                    lowered = true;
                    (
                        fixture_integer_sub(&value, &fixture_integer_value(1000)),
                        strict,
                    )
                }
            }));
        }
    }
    assert!(lowered, "a zone with a finite bound");
    forged.nodes[target].zone = fsl_replay::StoredZone::new(dim, bounds).expect("dim * dim bounds");
    assert!(
        !crate::timed_zone_checker::zone_of(&forged.nodes[target].zone)
            .is_canonical(&ctx)
            .expect("the matrix fits the fixture bounds")
    );
    forged
}

/// A node zone the writer stored without closing it is a forged member: the
/// checker refuses it as malformed at its node, whatever the claim.
#[trace("FR-245-AC-14")]
#[test]
fn a_node_zone_that_is_not_its_own_closure_is_malformed_at_its_node() {
    let (world, certificate) = no_late_reply();
    assert_verdict(
        &(verdict(&world, &certificate)),
        &(ZoneCertificateVerdict::Accepted),
    );
    let target = certificate.nodes.len() - 1;
    let forged = with_unclosed_zone(&certificate, target);
    assert_verdict(
        &(verdict(&world, &forged)),
        &(rejected(CertificateRule::Malformed, node(target))),
    );
}

/// The canonical-zone check comes after the obligation refusal and the
/// certificate budgets: a certificate with an unclosed zone checked for
/// another item is still refused as that item's stale obligation, and with
/// `max_certificate_edges` or `max_certificate_bytes` 1 it still stops at
/// that limit, not as malformed.
#[trace("FR-245-AC-14")]
#[test]
fn an_unclosed_zone_does_not_change_the_obligation_or_limit_outcome() {
    let (world, certificate) = no_late_reply();
    let forged = with_unclosed_zone(&certificate, certificate.nodes.len() - 1);
    let other = ItemObligation {
        subject: serde_json::Value::String(SUBJECT.to_owned()),
        kind: ObligationKind::DeadlockFreedom,
        reductions: fsl_route::reductions::ObligationReductions::default(),
    };
    let refusal = fsl_replay::check_zone_certificate(
        fsl_replay::ZoneCertificateRequest {
            identity: world.system().identity_limits(),
            subject: fsl_replay::checked_subject(&(world.request()), Vec::new())
                .expect("the zone subject names its package"),
            package_provision: Ok(Some(&crate::timed_world::package_provision(
                &world.package,
                world.request().limits.emit,
            ))),
            model: "M",
            max_clocks: fsl_eval::simulation::model::DEFAULT_MAX_CLOCKS,
            item: fsl_replay::CertifiedItem::DeadlockFreedom,
        },
        &other,
        &fsl_replay::read_stored_certificate(&forged, &crate::route::TestRoot::new().exec())
            .expect("a matrix"),
        CertificateCheckLimits::default(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect_err("another item's obligation");
    assert!(matches!(
        refusal,
        ZoneCertificateRefusal::ObligationMismatch { certificate, item }
            if certificate.as_ref() == &forged.obligation && item.as_ref() == &other
    ));
    for (limits, limit) in [
        (
            CertificateCheckLimits {
                max_certificate_edges: 1,
                ..CertificateCheckLimits::default()
            },
            ModelCheckLimit::CertificateMaxEdges,
        ),
        (
            CertificateCheckLimits {
                max_certificate_bytes: 1,
                ..CertificateCheckLimits::default()
            },
            ModelCheckLimit::CertificateMaxBytes,
        ),
    ] {
        assert_verdict(
            &((check(&world, &forged, limits))
                .expect("the original certificate check returns a verdict")),
            &(ZoneCertificateVerdict::Stopped(IncompleteCause::Stopped {
                stop: Box::new(limit.stop_record(1, None)),
            })),
        );
    }
}

/// The edge budget counts edges only: an honest certificate is accepted with
/// `max_certificate_edges` set to exactly its edge count.
#[trace("FR-245-AC-15")]
#[test]
fn an_honest_certificate_is_accepted_at_exactly_its_edge_budget() {
    let (world, certificate) = no_late_reply();
    let edges = u64::try_from(certificate.edges.len()).expect("a small count");
    assert!(
        certificate.nodes.len() > 1 && edges > 0,
        "the fixture has nodes and edges"
    );
    assert_verdict(
        &((check(
            &world,
            &certificate,
            CertificateCheckLimits {
                max_certificate_edges: edges,
                ..CertificateCheckLimits::default()
            },
        ))
        .expect("the original certificate check returns a verdict")),
        &(ZoneCertificateVerdict::Accepted),
    );
}

/// The least source of an edge into `target`.
fn first_source(certificate: &Certificate, target: usize) -> usize {
    certificate
        .edges
        .iter()
        .filter(|edge| edge.to == target && edge.from != target)
        .map(|edge| edge.from)
        .min()
        .expect("an edge into the node")
}

/// `certificate` without node `removed` and the edges at it, the other
/// indices renumbered. `removed` is on no part of `admitted`.
fn without_node(certificate: &Certificate, removed: usize) -> Certificate {
    let renumber = |node: usize| if node > removed { node - 1 } else { node };
    let mut kept = Vec::new();
    let mut edges = Vec::new();
    let mut tampered = copy_certificate(certificate);
    for (index, mut edge) in std::mem::take(&mut tampered.edges).into_iter().enumerate() {
        if edge.from == removed || edge.to == removed {
            continue;
        }
        kept.push(index);
        edge.from = renumber(edge.from);
        edge.to = renumber(edge.to);
        edges.push(edge);
    }
    let edge_of = |old: usize| {
        kept.iter()
            .position(|&index| index == old)
            .expect("an admitted edge is kept")
    };
    tampered.nodes.remove(removed);
    tampered.edges = edges;
    if let Some(components) = &mut tampered.components {
        components.numbering.remove(removed);
    }
    tampered.initials = certificate.initials.iter().map(|&n| renumber(n)).collect();
    tampered.admitted.as_mut().unwrap().start =
        renumber(certificate.admitted.as_ref().unwrap().start);
    tampered.admitted.as_mut().unwrap().path = certificate
        .admitted
        .as_ref()
        .unwrap()
        .path
        .iter()
        .map(|&e| edge_of(e))
        .collect();
    tampered.admitted.as_mut().unwrap().target =
        match &certificate.admitted.as_ref().unwrap().target {
            DivergentTarget::Quiescent(n) => DivergentTarget::Quiescent(renumber(*n)),
            DivergentTarget::Terminal(n) => DivergentTarget::Terminal(renumber(*n)),
            DivergentTarget::Cycle(cycle) => {
                DivergentTarget::Cycle(cycle.iter().map(|&e| edge_of(e)).collect())
            }
        };
    tampered
}

/// FR-245-AC-1 (TC-700): FR-244-AC-1's certificate, `NoLateReply` over
/// `Rpc` with `T = 4 ms`, is accepted, and so is the deadlock-freedom
/// item's over the same subject. FR-244-AC-2's and AC-3's are accepted in
/// `crate::zone_live_certificate`.
#[trace("TC-700", "FR-244-AC-1")]
#[test]
fn the_search_certificates_are_accepted() {
    let (world, certificate) = no_late_reply();
    assert_verdict(
        &(verdict(&world, &certificate)),
        &(ZoneCertificateVerdict::Accepted),
    );
    let deadlock_free = proved(deadlock(&world));
    assert_verdict(
        &(verdict(&world, &deadlock_free)),
        &(ZoneCertificateVerdict::Accepted),
    );
}

/// ADR-018 V-6: the core refuses a certificate when a reached timed
/// successor relation contains a refused operation guard.
#[trace("FR-245-AC-13")]
#[test]
fn a_refused_timed_guard_does_not_supply_certificate_edges() {
    let (base, certificate) = no_late_reply();
    let claim = "temporal NoLateReply using inf over (c: M::Call) clock \"model-steps\" on origin \
         { always holds(not c.late) }\n";
    let body = crate::analyze_family_support::rpc_body_with(4, ">= 1", ">=", claim).replace(
        "not self.inflight and (self.phase = 2 or self.phase = 3)",
        "narrow(self.phase + 3) >= 0",
    );
    let body = format!(
        "function narrow using v(n: Integer): Int[0, 2] pure {{ n }}\n\
         function undefined_remainder using v(n: Integer): Integer pure {{ 6 mod n }}\n\
         pre UndefinedSend using v on M::Call::send {{ undefined_remainder(self.phase) >= 0 }}\n{body}"
    );
    let refused = crate::timed_world::world_with_mode(
        &crate::zone_search::rpc_document(),
        &format!("{}{}", crate::zone_search::TIMED, INFINITE),
        &body,
        filament_semantic_value::checking::CheckMode::Kernel,
    );
    assert_eq!(
        base.package.checked().temporal_clauses()[0].clause().name(),
        "NoLateReply"
    );
    let system = refused.system();
    let timed = TimedSystem::new(&system, "M", &crate::route::TestRoot::new().exec())
        .unwrap_or_else(|refusal| std::panic::panic_any(refusal));
    let expansion = timed
        .guarded_expansion(
            timed
                .initial(&crate::route::TestRoot::new().exec())
                .unwrap_or_else(|stop| std::panic::panic_any(stop))
                .remove(0)
                .discrete(),
            &mut crate::route::TestRoot::new().exec(),
        )
        .unwrap_or_else(|stop| std::panic::panic_any(stop));
    assert!(expansion.undefined.is_some(), "one guard is undefined");
    assert!(expansion.refused.is_some(), "another guard is refused");
    let clause_node = &refused.package.checked().temporal_clauses()[0];
    let check = fsl_replay::check_zone_certificate(
        fsl_replay::ZoneCertificateRequest {
            identity: refused.system().identity_limits(),
            subject: fsl_replay::checked_subject(&(refused.request()), Vec::new())
                .expect("the zone subject names its package"),
            package_provision: Ok(Some(&crate::timed_world::package_provision(
                &refused.package,
                refused.request().limits.emit,
            ))),
            model: "M",
            max_clocks: fsl_eval::simulation::model::DEFAULT_MAX_CLOCKS,
            item: fsl_replay::CertifiedItem::Clause {
                claim: fsl_replay::node_occurrence(clause_node),
            },
        },
        &certificate.obligation,
        &fsl_replay::read_stored_certificate(&certificate, &crate::route::TestRoot::new().exec())
            .expect("a matrix"),
        CertificateCheckLimits::default(),
        &mut crate::route::TestRoot::new().exec(),
    );
    assert_verdict(
        &((check).expect("the original certificate check returns a verdict")),
        &(rejected(CertificateRule::BadState, node(0))),
    );
}

/// Part of FR-245-AC-2 and FR-245-AC-7 (TC-700, TC-1197): each tampering of
/// `NoLateReply`'s certificate is rejected at its rule and locus. Removing
/// a node leaves the first edge that named it `SuccessorMissing` at that
/// edge's source; shrinking a node's zone to its origin point does the
/// same; lowering an LU bound below the computed one is `Malformed` at
/// `bounds`; cutting `admitted` after `send` to end at its non-quiescent
/// target is `WitnessFails` there; an initial node that does not hold the
/// initial state is `InitialMissing` at that state. The backward edge and
/// the component reason are tampered in `crate::zone_live_certificate`;
/// the bad node is FR-245-AC-5's, over `Lock`.
#[trace("TC-700", "TC-1197", "FR-245-AC-7")]
#[test]
fn each_tampering_is_rejected_at_its_rule_and_locus() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let (world, certificate) = no_late_reply();
    let last = certificate.nodes.len() - 1;
    assert!(!certificate.initials.contains(&last));
    assert_eq!(
        certificate.admitted.as_ref().unwrap().target,
        DivergentTarget::Quiescent(0)
    );
    let removed = without_node(&certificate, last);
    assert_verdict(
        &(verdict(&world, &removed)),
        &(rejected(
            CertificateRule::SuccessorMissing,
            node(first_source(&certificate, last)),
        )),
    );

    let mut shrunk = copy_certificate(&certificate);
    let send = shrunk
        .edges
        .iter()
        .find(|edge| edge.from == 0 && edge.to != 0)
        .expect("an edge out of the initial node")
        .to;
    let root = crate::route::TestRoot::new();
    shrunk.nodes[send].zone = crate::timed_zone_checker::stored_of(&fixture_zone_result(
        Zone::zero(shrunk.nodes[send].zone.dim(), &root.exec()),
        "the zero zone fits",
    ));
    assert_verdict(
        &(verdict(&world, &shrunk)),
        &(rejected(
            CertificateRule::SuccessorMissing,
            node(first_source(&certificate, send)),
        )),
    );

    let mut lowered = copy_certificate(&certificate);
    let upper = lowered.lu_bounds.upper[0]
        .as_ref()
        .expect("x is compared from above");
    lowered.lu_bounds.upper[0] = Some(fixture_integer_sub(upper, &fixture_integer_value(1)));
    assert_verdict(
        &(verdict(&world, &lowered)),
        &(rejected(
            CertificateRule::Malformed,
            CertificateLocus::CertificateMember(CertificateMember::Bounds),
        )),
    );

    let mut cut = copy_certificate(&certificate);
    let edge = cut
        .edges
        .iter()
        .position(|edge| edge.from == 0 && edge.to != 0)
        .expect("an edge out of the initial node");
    let target = cut.edges[edge].to;
    cut.admitted.as_mut().unwrap().path = vec![edge];
    cut.admitted.as_mut().unwrap().target = DivergentTarget::Quiescent(target);
    assert_verdict(
        &(verdict(&world, &cut)),
        &(rejected(CertificateRule::WitnessFails, node(target))),
    );

    let mut misplaced = copy_certificate(&certificate);
    misplaced.initials = vec![target];
    let CertificateLocus::ModelState(state_key) = (match verdict(&world, &misplaced) {
        ZoneCertificateVerdict::Rejected(CertificateRejection {
            rule: CertificateRule::InitialMissing,
            at,
        }) => at,
        other => panic!("expected InitialMissing, got {other:?}"),
    }) else {
        panic!("the initial discrete state's locus");
    };
    assert_eq!(state_key, certificate.nodes[0].state_key.clone());
    let written = state_locus(&state_key);
    assert_written_rejection(
        TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected {
            rule: CertificateRule::InitialMissing,
            at: fsl_replay::SharedCertificateLocus::try_new(
                CertificateLocus::ModelState(state_key),
                fsl_replay_base::test_support::fixture_bounds(),
                fsl_replay_base::test_support::fixture_storage(),
            )
            .expect("the actual fixture request admits its original locus"),
        }),
        "initial-missing",
        "StateLocus",
        &written,
        &mut output_admission,
    );
}

/// Part of FR-245-AC-3 (TC-700): `NoLateReply`'s certificate checked for the
/// deadlock-freedom item refuses `stale_dependency`, naming both
/// obligations; with `max_certificate_edges` 1 the check stops at that
/// limit and value, and with `max_certificate_bytes` 1 at that one. Not
/// covered: the source edit, whose FR-098 recompile waits on S4 writing a
/// timed model's members (QSL-580).
#[trace("TC-700", "FR-245-AC-3")]
#[test]
fn identity_and_budgets_are_checked_first() {
    let (world, certificate) = no_late_reply();
    let other = ItemObligation {
        subject: serde_json::Value::String(SUBJECT.to_owned()),
        kind: ObligationKind::DeadlockFreedom,
        reductions: fsl_route::reductions::ObligationReductions::default(),
    };
    let refusal = fsl_replay::check_zone_certificate(
        fsl_replay::ZoneCertificateRequest {
            identity: world.system().identity_limits(),
            subject: fsl_replay::checked_subject(&(world.request()), Vec::new())
                .expect("the zone subject names its package"),
            package_provision: Ok(Some(&crate::timed_world::package_provision(
                &world.package,
                world.request().limits.emit,
            ))),
            model: "M",
            max_clocks: fsl_eval::simulation::model::DEFAULT_MAX_CLOCKS,
            item: fsl_replay::CertifiedItem::DeadlockFreedom,
        },
        &other,
        &fsl_replay::read_stored_certificate(&certificate, &crate::route::TestRoot::new().exec())
            .expect("a matrix"),
        CertificateCheckLimits::default(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect_err("another item's obligation");
    assert_eq!(
        refusal.code(),
        fsl_foundation::diagnostic::Code::StaleDependency
    );
    assert!(matches!(
        refusal,
        ZoneCertificateRefusal::ObligationMismatch { certificate: refused, item }
            if refused.as_ref() == &certificate.obligation && item.as_ref() == &other
    ));

    for (limits, limit) in [
        (
            CertificateCheckLimits {
                max_certificate_edges: 1,
                ..CertificateCheckLimits::default()
            },
            ModelCheckLimit::CertificateMaxEdges,
        ),
        (
            CertificateCheckLimits {
                max_certificate_bytes: 1,
                ..CertificateCheckLimits::default()
            },
            ModelCheckLimit::CertificateMaxBytes,
        ),
    ] {
        assert_verdict(
            &((check(&world, &certificate, limits))
                .expect("the original certificate check returns a verdict")),
            &(ZoneCertificateVerdict::Stopped(IncompleteCause::Stopped {
                stop: Box::new(limit.stop_record(1, None)),
            })),
        );
    }
    assert_eq!(
        ModelCheckLimit::CertificateMaxEdges.setting(),
        "certificate_check.max_certificate_edges"
    );
}

/// FR-245-AC-5 (TC-700): FR-244-AC-4's `Lock` certificate is accepted;
/// without its `locked` mark the node `(B, x <= 1)` is `BadState`; and the
/// same certificate over the variant's state keys, its `L` raised to the
/// variant's 0, checked over the
/// variant where `ping` resets `x` is
/// `BadState` at that `locked` node, from which the `ping` cycle, which
/// now lets time diverge, is reachable.
#[trace("TC-700", "FR-245-AC-5")]
#[test]
fn a_locked_node_is_checked_for_divergence() {
    let world = lock();
    let certificate = proved(claim(&world, ZoneCheckLimits::default(), &Cancel::new()));
    assert_verdict(
        &(verdict(&world, &certificate)),
        &(ZoneCertificateVerdict::Accepted),
    );
    let mut no_admitted = copy_certificate(&certificate);
    no_admitted.admitted = None;
    assert_verdict(
        &verdict(&world, &no_admitted),
        &rejected(
            CertificateRule::Malformed,
            CertificateLocus::CertificateMember(CertificateMember::Admitted),
        ),
    );
    let locked = certificate
        .nodes
        .iter()
        .position(|node| node.locked)
        .expect("a locked node");
    let mut unmarked = copy_certificate(&certificate);
    unmarked.nodes[locked].locked = false;
    assert_verdict(
        &(verdict(&world, &unmarked)),
        &(rejected(CertificateRule::BadState, node(locked))),
    );
    // The variant's certificate: the same graph over the variant's state
    // keys (`A` and `B`) and transition identities (`go` and `ping`), whose reset compares `x` with 0 from below, so its
    // bounds carry `L = 0`.
    let resetting = lock_resetting(true);
    let system = resetting.system();
    let timed = TimedSystem::new(&system, "M", &crate::route::TestRoot::new().exec())
        .unwrap_or_else(|refusal| std::panic::panic_any(refusal));
    let start = timed
        .initial(&crate::route::TestRoot::new().exec())
        .unwrap_or_else(|stop| std::panic::panic_any(stop))
        .remove(0);
    let key = |state: &fsl_eval::simulation::model::ModelSimState| {
        system
            .state_key(
                state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &crate::route::TestRoot::new().exec(),
            )
            .unwrap_or_else(|stop| std::panic::panic_any(stop))
            .1
    };
    let a = key(start.discrete());
    let (_, gone) = timed
        .steps(&start, &mut crate::route::TestRoot::new().exec())
        .unwrap_or_else(|stop| std::panic::panic_any(stop))
        .into_iter()
        .find(|(step, _)| step.operation().contains("Call/go\""))
        .expect("`go` is enabled");
    let b = key(gone.discrete());
    let old_a = certificate.nodes[certificate.initials[0]].state_key.clone();
    let mut reset_bounds = copy_certificate(&certificate);
    for listed in &mut reset_bounds.nodes {
        listed.state_key = if listed.state_key == old_a {
            a.clone()
        } else {
            b.clone()
        };
    }
    let transition = |state: &fsl_eval::simulation::model::ModelSimState, operation: &str| {
        timed
            .guarded_steps(state, &mut crate::route::TestRoot::new().exec())
            .unwrap_or_else(|stop| std::panic::panic_any(stop))
            .into_iter()
            .find(|step| step.operation().contains(&format!("Call/{operation}\"")))
            .expect("the step is enabled")
            .transition()
            .clone()
    };
    let go = transition(start.discrete(), "go");
    let ping = transition(gone.discrete(), "ping");
    for edge in &mut reset_bounds.edges {
        let old = edge.transition.as_ref().expect("a step");
        edge.transition = Some(if old.operation().contains("Call/go\"") {
            go.clone()
        } else {
            ping.clone()
        });
    }
    reset_bounds.lu_bounds.lower[0] = Some(fixture_integer_value(0));
    assert_verdict(
        &(verdict(&resetting, &reset_bounds)),
        &(rejected(CertificateRule::BadState, node(locked))),
    );
}

/// FR-245-AC-7 (TC-1197): the zone loci are written in FSpec FR-331's
/// `{node}`, `{edge}`, `{component}` and `{member}` forms, each index an
/// integer `Count`, and FR-331's schema admits each written cause and not
/// its decimal-string index.
#[trace("TC-1197", "FR-245-AC-7")]
#[test]
fn zone_loci_are_written_in_their_fr331_forms() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let schema = provider_definition("CertificateRejected");
    for (rule, spelled, locus, member, index) in [
        (CertificateRule::BadState, "bad-state", node(3), "node", 3),
        (
            CertificateRule::BackwardEdge,
            "backward-edge",
            CertificateLocus::ZoneEdge {
                edge: 7,
                verdict: None,
            },
            "edge",
            7,
        ),
        (
            CertificateRule::WitnessFails,
            "witness-fails",
            CertificateLocus::ZoneComponent { component: 0 },
            "component",
            0,
        ),
    ] {
        let locus = fsl_replay::SharedCertificateLocus::try_new(
            locus,
            fsl_replay_base::test_support::fixture_bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        )
        .expect("the actual fixture request admits its original locus");
        let mut cause = written_cause(
            TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected { rule, at: locus }),
            &mut output_admission,
        );
        assert_eq!(
            cause,
            serde_json::json!(
                {"type": "certificate-rejected", "rule": spelled, "at": {member: index}}
            )
        );
        assert_valid(&schema, &cause, spelled);
        cause["at"][member] = serde_json::json!(index.to_string());
        assert!(!schema.is_valid(&cause), "{cause}");
    }
    for (locus, written) in [
        (
            CertificateLocus::CertificateMember(CertificateMember::Bounds),
            serde_json::json!({"member": "bounds"}),
        ),
        (
            CertificateLocus::CertificateMember(CertificateMember::Divergence),
            serde_json::json!({"member": "divergence"}),
        ),
    ] {
        assert_eq!(serde_json::to_value(&locus).expect("a locus"), written);
    }
}

#[trace("FR-235-AC-2")]
#[test]
fn a_missing_zone_successor_cannot_be_certified_by_the_caller() {
    let limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut owner = crate::analyze_cli_support::output_admission_for_limits(&limits);
    let world = rpc(4);
    let proof = claim(&world, ZoneCheckLimits::default(), &Cancel::new());
    let ZoneCheckOutcome::Holds { certificate, stats } = &proof else {
        panic!("expected the intact proof");
    };
    let tampered: Outcome = ZoneCheckOutcome::Holds {
        certificate: Box::new(without_node(certificate, certificate.nodes.len() - 1)),
        stats: *stats,
    };
    let record = settle_zone_check(
        ZoneItem::Outcome(&tampered),
        crate::zone_replay::settlement_request(
            &world,
            fsl_replay::CertifiedItem::Clause {
                claim: crate::zone_search::claim_occurrence(&world),
            },
            CertificateCheckLimits::default(),
            Default::default(),
        ),
        &mut owner,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("settlement");
    assert!(
        matches!(
            record.value().native_value(),
            TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected { .. })
        ),
        "{record:?}"
    );
}

/// Part of FR-235-AC-2 (TC-690): `NoLateReply` over `Rpc` with `T = 4 ms`,
/// decided by the zone search, settles `Proved{ZoneCertified, Certified}`
/// once the core accepts its certificate; with one node removed it settles
/// `inconclusive`, `CertificateRejected`. `Settles` is
/// [`a_settles_proof_settles_through_the_core_checker`].
#[trace("TC-690")]
#[test]
fn a_zone_proof_settles_through_the_core_checker() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);

    let world = rpc(4);
    let proof = claim(&world, ZoneCheckLimits::default(), &Cancel::new());
    let mut settle = |outcome: &Outcome| {
        settle_zone_check(
            ZoneItem::Outcome(outcome),
            crate::zone_replay::settlement_request(
                &world,
                fsl_replay::CertifiedItem::Clause {
                    claim: crate::zone_search::claim_occurrence(&world),
                },
                CertificateCheckLimits::default(),
                Default::default(),
            ),
            &mut output_admission,
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("the fixture native construction succeeds")
    };
    let record = settle(&proof);
    assert!(matches!(
        (record.value()).native_value(),
        TerminalValue::Proved {
            basis: ProofBasis::ZoneCertified,
            certification: fsl_replay::Certification::Certified,
        }
    ));
    let ZoneCheckOutcome::Holds { certificate, stats } = &proof else {
        panic!("a proof");
    };
    let last = certificate.nodes.len() - 1;
    let tampered: Outcome = ZoneCheckOutcome::Holds {
        certificate: Box::new(without_node(certificate, last)),
        stats: *stats,
    };
    let record = settle(&tampered);
    let TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected { rule, at }) =
        record.value().native_value()
    else {
        panic!("the original successor rejection is retained");
    };
    assert_eq!(*rule, CertificateRule::SuccessorMissing);
    assert!(
        matches!(at.as_locus(), CertificateLocus::ZoneNode { node } if *node == u64::try_from(first_source(certificate, last)).expect("small node index"))
    );
}

/// Part of FR-235-AC-2 (TC-690): `Settles` over `Rpc` with `T = 4 ms`, a
/// TT-3 claim decided on the liveness product with FR-242's timed claim
/// automaton, settles `Proved{ZoneCertified, Certified}` once the core,
/// rebuilding the automaton itself, accepts its certificate; with one node
/// removed it settles `inconclusive`, `CertificateRejected`.
#[trace("TC-690")]
#[test]
fn a_settles_proof_settles_through_the_core_checker() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);

    let world = crate::zone_mitl::settles(4, "[0 ms, 3 ms]");
    let proof = claim(&world, ZoneCheckLimits::default(), &Cancel::new());
    let mut settle = |outcome: &Outcome| {
        settle_zone_check(
            ZoneItem::Outcome(outcome),
            crate::zone_replay::settlement_request(
                &world,
                fsl_replay::CertifiedItem::Clause {
                    claim: crate::zone_search::claim_occurrence(&world),
                },
                CertificateCheckLimits::default(),
                Default::default(),
            ),
            &mut output_admission,
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("the fixture native construction succeeds")
    };
    assert!(matches!(
        (settle(&proof).value()).native_value(),
        TerminalValue::Proved {
            basis: ProofBasis::ZoneCertified,
            certification: fsl_replay::Certification::Certified,
        }
    ));
    let ZoneCheckOutcome::Holds { certificate, stats } = &proof else {
        panic!("a proof");
    };
    let last = certificate.nodes.len() - 1;
    let tampered: Outcome = ZoneCheckOutcome::Holds {
        certificate: Box::new(without_node(certificate, last)),
        stats: *stats,
    };
    assert!(matches!(
        settle(&tampered).value().native_value(),
        TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected { .. })
    ));
}

/// `certificate` with its obligation renamed to `world`'s first clause, so
/// it is checked as a proof of that clause.
pub(crate) fn retarget(mut certificate: Certificate, world: &World) -> Certificate {
    certificate.obligation = ItemObligation {
        subject: serde_json::Value::String(SUBJECT.to_owned()),
        kind: ObligationKind::Authored(fsl_replay::node_occurrence(
            &world.package.checked().temporal_clauses()[0],
        )),
        reductions: fsl_route::reductions::ObligationReductions::default(),
    };
    certificate
}

/// `flip` moves phase 0 to 1, or with `nondet` to 1 or 2, under one
/// transition identity; `back` returns from 1. The claim is `always
/// holds(not (c.phase = 2))`.
pub(crate) fn flip(nondet: bool) -> World {
    let post = if nondet {
        "self.phase = 1 or self.phase = 2"
    } else {
        "self.phase = 1"
    };
    world(
        &document(&["x"], &[("flip", &["phase"]), ("back", &["phase"])]),
        INFINITE,
        &format!(
            "{DENSE}\
             pre Flip using v on M::Call::flip {{ self.phase = 0 }}\n\
             post Flipped using v on M::Call::flip {{ {post} }}\n\
             pre Back using v on M::Call::back {{ self.phase = 1 }}\n\
             post Backed using v on M::Call::back {{ self.phase = 0 }}\n\
             temporal NoTwo using inf over (c: M::Call) clock \"model-steps\" on origin \
             {{ always holds(not (c.phase = 2)) }}\n"
        ),
    )
}

/// FR-245 (SR-1637001 FND-001): a successor is matched to an edge by its
/// post-state too. When one transition identity has two posts, the
/// deterministic model's certificate, which lists one, is rejected
/// `SuccessorMissing` over the nondeterministic model, which EN-6 refutes.
#[trace("TC-700")]
#[test]
fn a_successor_is_matched_by_its_post_state() {
    let nondet = flip(true);
    let honest = claim(&nondet, ZoneCheckLimits::default(), &Cancel::new());
    assert_eq!(summary(&honest), "Violated");
    let det = flip(false);
    let certificate = retarget(
        proved(claim(&det, ZoneCheckLimits::default(), &Cancel::new())),
        &nondet,
    );
    assert_verdict(
        &(verdict(&nondet, &certificate)),
        &(rejected(CertificateRule::SuccessorMissing, node(0))),
    );
}

/// FR-245 (SR-1637001 FND-002): the deadlock-freedom item's coverage is
/// read under the aM bisimulation, which preserves deadlocks. `go` is
/// guarded by `x <= 1 ms`, so the model deadlocks past 1; node zones capped
/// at `x <= 1`, which cover every valuation under the aLU simulation, do
/// not cover the initial zone and are rejected.
#[trace("TC-700")]
#[test]
fn a_deadlock_is_not_hidden_by_coverage() {
    let guarded = world(
        &document(&["x"], &[("go", &[])]),
        INFINITE,
        &format!(
            "{DENSE}\
             pre Go using v on M::Call::go {{ self.x <= 1 ms }}\n\
             temporal StaysA using inf over (c: M::Call) clock \"model-steps\" on origin \
             {{ always holds(c.phase = 0) }}\n"
        ),
    );
    assert_eq!(summary(&deadlock(&guarded)), "Undecided");
    let mut certificate = proved(claim(&guarded, ZoneCheckLimits::default(), &Cancel::new()));
    certificate.obligation.kind = ObligationKind::DeadlockFreedom;
    let scale = certificate.scale.fixture_copy();
    for listed in &mut certificate.nodes {
        crate::timed_zone_checker::edit_zone(&mut listed.zone, |zone| {
            let root = crate::route::TestRoot::new();
            fixture_zone_result(zone.constrain(1, 0, &scale, false, &root.exec()), "a clock");
        });
    }
    assert!(matches!(
        verdict(&guarded, &certificate),
        ZoneCertificateVerdict::Rejected(CertificateRejection {
            rule: CertificateRule::InitialMissing,
            ..
        })
    ));
}

/// `go` needs `x >= 2 ms` to leave phase 0, where with `invariant` time is
/// held to `x <= 1 ms`, so every behaviour is time-locked.
pub(crate) fn stuck(invariant: bool) -> World {
    let held = if invariant {
        "time invariant Stuck when { self.phase = 0 } { self.x <= 1 ms }\n"
    } else {
        ""
    };
    world(
        &document(&["x"], &[("go", &["phase"])]),
        INFINITE,
        &format!(
            "{DENSE}\
             pre Go using v on M::Call::go {{ self.phase = 0 and self.x >= 2 ms }}\n\
             post Gone using v on M::Call::go {{ self.phase = 1 }}\n\
             {held}\
             temporal Fine using inf over (c: M::Call) clock \"model-steps\" on origin \
             {{ always holds(not (c.phase = 2)) }}\n"
        ),
    )
}

/// FR-245 (SR-1637001 FND-003): `admitted` is recomputed in exact zones
/// held to each state's own invariants. Over the time-locked model, which
/// EN-6 finds has no admitted behaviour, a free model's certificate whose
/// `admitted` path takes `go` to the quiescent phase 1 is rejected
/// `WitnessFails` at its start: no valuation within `x <= 1` takes `go`,
/// so the edge holds no successor.
#[trace("TC-700")]
#[test]
fn an_admitted_path_is_one_some_behaviour_takes() {
    let locked = stuck(true);
    assert_eq!(
        summary(&claim(&locked, ZoneCheckLimits::default(), &Cancel::new())),
        "Undecided"
    );
    let free = stuck(false);
    let mut certificate = retarget(
        proved(claim(&free, ZoneCheckLimits::default(), &Cancel::new())),
        &locked,
    );
    certificate.lu_bounds.upper[0] = Some(certificate.scale.fixture_copy());
    let go = certificate
        .edges
        .iter()
        .position(|edge| edge.from == 0 && edge.to != 0)
        .expect("go");
    let target = certificate.edges[go].to;
    certificate.admitted.as_mut().unwrap().start = 0;
    certificate.admitted.as_mut().unwrap().path = vec![go];
    certificate.admitted.as_mut().unwrap().target = DivergentTarget::Quiescent(target);
    assert_verdict(
        &(verdict(&locked, &certificate)),
        &(rejected(CertificateRule::WitnessFails, node(0))),
    );
}

/// `Lock` with a second clock `w`, bounded only by an invariant of a phase
/// never reached; `ping` resets `x` when `resets`.
pub(crate) fn lock_with_w(resets: bool) -> World {
    let ping: &[&str] = if resets { &["x"] } else { &[] };
    let reset = if resets {
        "post Pinged using v on M::Call::ping { self.x = 0 ms }\n"
    } else {
        ""
    };
    world(
        &document(&["x", "w"], &[("go", &["phase"]), ("ping", ping)]),
        INFINITE,
        &format!(
            "{DENSE}\
             pre Go using v on M::Call::go {{ self.phase = 0 }}\n\
             post Gone using v on M::Call::go {{ self.phase = 1 }}\n\
             pre Ping using v on M::Call::ping {{ self.phase = 1 }}\n\
             {reset}\
             time invariant Locked when {{ self.phase = 1 }} {{ self.x <= 1 ms }}\n\
             time invariant Far when {{ self.phase = 3 }} {{ self.w <= 5 ms }}\n\
             temporal StaysA using inf over (c: M::Call) clock \"model-steps\" on origin \
             {{ always holds(c.phase = 0) }}\n"
        ),
    )
}

/// FR-245 (SR-1637001 FND-004): a set of nodes is Zeno only by a clock its
/// states' own invariants bound, never by bounds read from node zones.
/// The plain model's certificate, its nodes renamed to the variant in
/// which `ping` resets `x` and its zones bounding `w` as `x`, is rejected
/// `BadState` at the locked node: `ping` then lets time diverge, and EN-6
/// refutes the variant.
#[trace("TC-700")]
#[test]
fn a_zeno_set_is_bounded_by_its_own_invariants() {
    let plain = lock_with_w(false);
    let resetting = lock_with_w(true);
    assert_eq!(
        summary(&claim(
            &resetting,
            ZoneCheckLimits::default(),
            &Cancel::new()
        )),
        "Violated"
    );
    let certificate = proved(claim(&plain, ZoneCheckLimits::default(), &Cancel::new()));
    let system = resetting.system();
    let timed = TimedSystem::new(&system, "M", &crate::route::TestRoot::new().exec())
        .unwrap_or_else(|refusal| std::panic::panic_any(refusal));
    let start = timed
        .initial(&crate::route::TestRoot::new().exec())
        .unwrap_or_else(|stop| std::panic::panic_any(stop))
        .remove(0);
    let key = |state: &fsl_eval::simulation::model::ModelSimState| {
        system
            .state_key(
                state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &crate::route::TestRoot::new().exec(),
            )
            .unwrap_or_else(|stop| std::panic::panic_any(stop))
            .1
    };
    let (_, gone) = timed
        .steps(&start, &mut crate::route::TestRoot::new().exec())
        .unwrap_or_else(|stop| std::panic::panic_any(stop))
        .into_iter()
        .find(|(step, _)| step.operation().contains("Call/go\""))
        .expect("go");
    let transition = |state: &fsl_eval::simulation::model::ModelSimState, operation: &str| {
        timed
            .guarded_steps(state, &mut crate::route::TestRoot::new().exec())
            .unwrap_or_else(|stop| std::panic::panic_any(stop))
            .into_iter()
            .find(|step| step.operation().contains(&format!("Call/{operation}\"")))
            .expect("enabled")
            .transition()
            .clone()
    };
    let (a, b) = (key(start.discrete()), key(gone.discrete()));
    let (go, ping) = (
        transition(start.discrete(), "go"),
        transition(gone.discrete(), "ping"),
    );
    let initial_key = certificate.nodes[certificate.initials[0]].state_key.clone();
    let mut moved = retarget(certificate, &resetting);
    for listed in &mut moved.nodes {
        listed.state_key = if listed.state_key == initial_key {
            a.clone()
        } else {
            b.clone()
        };
    }
    for edge in &mut moved.edges {
        let old = edge.transition.as_ref().expect("a step");
        edge.transition = Some(if old.operation().contains("Call/go\"") {
            go.clone()
        } else {
            ping.clone()
        });
    }
    let x = moved
        .lu_bounds
        .upper
        .iter()
        .position(|upper| upper.as_ref() == Some(&moved.scale))
        .expect("x's place");
    moved.lu_bounds.lower[x] = Some(fixture_integer_value(0));
    let locked = moved
        .nodes
        .iter()
        .position(|listed| listed.locked)
        .expect("the locked node");
    assert_verdict(
        &(verdict(&resetting, &moved)),
        &(rejected(CertificateRule::BadState, node(locked))),
    );
}

/// `bad` needs `x < 1/2 ms`; with `reachable` false it is never enabled.
/// An invariant of an unreached phase compares `x` with 3.
fn half_guard(reachable: bool) -> World {
    let pre = if reachable {
        "self.phase = 0"
    } else {
        "self.phase = 3"
    };
    world(
        &document(&["x"], &[("bad", &["phase"])]),
        INFINITE,
        &format!(
            "{DENSE}\
             pre Bad using v on M::Call::bad {{ {pre} and self.x < rational(1, 2) ms }}\n\
             post Badded using v on M::Call::bad {{ self.phase = 2 }}\n\
             time invariant Far when {{ self.phase = 3 }} {{ self.x <= 3 ms }}\n\
             temporal NoTwo using inf over (c: M::Call) clock \"model-steps\" on origin \
             {{ always holds(not (c.phase = 2)) }}\n"
        ),
    )
}

/// FR-245 (SR-1637001 FND-005): every constant, not only each clock's
/// largest, must be exact at the scale. The unreachable-guard model's
/// certificate at scale 1 is rejected `Malformed` at `scale` over the model
/// whose `bad` is enabled while `x < 1/2`, which EN-6 refutes.
#[trace("TC-700")]
#[test]
fn every_constant_is_exact_at_the_scale() {
    let real = half_guard(true);
    assert_eq!(
        summary(&claim(&real, ZoneCheckLimits::default(), &Cancel::new())),
        "Violated"
    );
    let sibling = half_guard(false);
    let mut certificate = retarget(
        proved(claim(&sibling, ZoneCheckLimits::default(), &Cancel::new())),
        &real,
    );
    certificate.scale = fixture_integer_value(1);
    certificate.lu_bounds.upper[0] = Some(fixture_integer_value(i128::from(3_i64)));
    assert_verdict(
        &(verdict(&real, &certificate)),
        &(rejected(
            CertificateRule::Malformed,
            CertificateLocus::CertificateMember(CertificateMember::Scale),
        )),
    );
}

/// A model whose divergence cycle leaves a clock unreset: `loop`, guarded
/// `y >= 1`, resets `y`, held to `y <= 2`, while `x` grows forever.
pub(crate) fn drifting() -> World {
    world(
        &document(&["x", "y"], &[("loop", &["y"])]),
        INFINITE,
        &format!(
            "{DENSE}\
             pre Loop using v on M::Call::loop {{ self.y >= 1 ms }}\n\
             post Looped using v on M::Call::loop {{ self.y = 0 ms }}\n\
             time invariant Busy when {{ self.phase = 0 }} {{ self.y <= 2 ms }}\n\
             temporal Fine using inf over (c: M::Call) clock \"model-steps\" on origin \
             {{ always holds(not (c.phase = 2)) }}\n"
        ),
    )
}

/// SR-1637001 FND-012, SR-1637002 FND-005: an honest certificate whose
/// `admitted` is a cycle that leaves `x` unreset, so that `x` drifts at
/// each repetition, is accepted for the clause and for the deadlock item.
/// The repetition check reads the cycle's edges again at each round,
/// against `max_certificate_edges`: a budget of the listed edges alone
/// stops it, naming the limit (SR-1637001 FND-013).
#[trace("TC-700")]
#[test]
fn a_cycle_that_leaves_a_clock_unreset_is_accepted() {
    let world = drifting();
    let certificates = [
        proved(claim(&world, ZoneCheckLimits::default(), &Cancel::new())),
        proved(deadlock(&world)),
    ];
    for certificate in &certificates {
        let DivergentTarget::Cycle(cycle) = &certificate.admitted.as_ref().unwrap().target else {
            panic!("a cycle witness, got {:?}", certificate.admitted);
        };
        assert!(!cycle.is_empty());
        assert_verdict(
            &(verdict(&world, certificate)),
            &(ZoneCertificateVerdict::Accepted),
        );
        let listed = u64::try_from(certificate.edges.len()).expect("a small count");
        assert_verdict(
            &((check(
                &world,
                certificate,
                CertificateCheckLimits {
                    max_certificate_edges: listed,
                    ..CertificateCheckLimits::default()
                },
            ))
            .expect("the original certificate check returns a verdict")),
            &(ZoneCertificateVerdict::Stopped(IncompleteCause::Stopped {
                stop: Box::new(ModelCheckLimit::CertificateMaxEdges.stop_record(
                    listed,
                    Some(fsl_foundation::stop_record::StopNeeded {
                        amount: filament_exact::Needed::Exact(listed + 1),
                        unit: fsl_foundation::stop_record::StopUnit::Count,
                    }),
                )),
            })),
        );
    }
}

/// FR-245: a certificate whose obligation is the request's own but names
/// another item than the recompiled one refuses `stale_dependency`, naming
/// both identities (SR-1637001 FND-014): a clause's proof read as the
/// deadlock-freedom item.
#[trace("TC-700")]
#[test]
fn an_identity_mismatch_names_both_identities() {
    let (world, certificate) = no_late_reply();
    let refusal = fsl_replay::check_zone_certificate(
        fsl_replay::ZoneCertificateRequest {
            identity: world.system().identity_limits(),
            subject: fsl_replay::checked_subject(&(world.request()), Vec::new())
                .expect("the zone subject names its package"),
            package_provision: Ok(Some(&crate::timed_world::package_provision(
                &world.package,
                world.request().limits.emit,
            ))),
            model: "M",
            max_clocks: fsl_eval::simulation::model::DEFAULT_MAX_CLOCKS,
            item: fsl_replay::CertifiedItem::DeadlockFreedom,
        },
        &certificate.obligation,
        &fsl_replay::read_stored_certificate(&certificate, &crate::route::TestRoot::new().exec())
            .expect("a matrix"),
        CertificateCheckLimits::default(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect_err("a clause's certificate");
    assert_eq!(
        refusal.code(),
        fsl_foundation::diagnostic::Code::StaleDependency
    );
    assert!(matches!(
        refusal,
        ZoneCertificateRefusal::IdentityMismatch { certificate, recompiled }
            if certificate.as_ref()
                == &ItemIdentity::Clause(fsl_replay::node_occurrence(
                    &world.package.checked().temporal_clauses()[0],
                ))
                && recompiled.as_ref() == &ItemIdentity::DeadlockFreedom
    ));
}

/// FR-235 over a checker refusal: a certificate the checker refuses as
/// naming another item settles `Inconclusive(ReplayRefused(stale_dependency))`,
/// as FR-127's row for a certificate of another package.
#[trace("TC-690")]
#[test]
fn a_refused_certificate_check_settles_stale() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);

    let world = rpc(4);
    let proof = claim(&world, ZoneCheckLimits::default(), &Cancel::new());
    let ZoneCheckOutcome::Holds { .. } = &proof else {
        panic!("a proof");
    };
    let cancel = Cancel::new();
    let mut request = crate::zone_replay::settlement_request(
        &world,
        fsl_replay::CertifiedItem::Clause {
            claim: crate::zone_search::claim_occurrence(&world),
        },
        CertificateCheckLimits::default(),
        Default::default(),
    );
    request.obligation.kind = ObligationKind::DeadlockFreedom;
    let record = settle_zone_check(
        ZoneItem::Outcome(&proof),
        request,
        &mut output_admission,
        &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
    )
    .expect("the independent checker refuses the conflicting item data");
    assert!(matches!(
        record.value().native_value(),
        TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(
            fsl_foundation::diagnostic::Code::StaleDependency
        ))
    ));
}

/// FSpec FR-418-AC-10 (TC-700): every certificate lists `initials`, never
/// empty; one whose `initials` is empty is `malformed` at the member
/// `initials`.
#[trace("TC-700", "FSpec-FR-418-AC-10")]
#[test]
fn a_certificate_with_no_initials_is_malformed_at_initials() {
    let (world, certificate) = no_late_reply();
    assert_verdict(
        &(verdict(&world, &certificate)),
        &(ZoneCertificateVerdict::Accepted),
    );
    let mut tampered = certificate;
    tampered.initials.clear();
    assert_verdict(
        &(verdict(&world, &tampered)),
        &(rejected(
            CertificateRule::Malformed,
            CertificateLocus::CertificateMember(CertificateMember::Initials),
        )),
    );
}

/// FSpec FR-331-AC-46 (TC-1197): the certificate-member locus names
/// exactly the members of FSpec's backend-provider schema, as a set,
/// each by its FR-331 spelling. The schema comes from the pinned FSpec package;
/// `initial` is no member.
#[trace("TC-1197", "FSpec-FR-331-AC-46")]
#[test]
fn the_certificate_members_are_the_reconciled_schema_set() {
    let schema = crate::published_fspec::json("proposals/backend-provider-v1/schema.json");
    let branches = schema["$defs"]["CertificateRejected"]["oneOf"]
        .as_array()
        .expect("the rejection branches");
    let [malformed] = branches
        .iter()
        .filter(|branch| {
            branch["properties"]["rule"]["const"] == "malformed"
                && branch["properties"]["at"]["required"] == serde_json::json!(["member"])
        })
        .collect::<Vec<_>>()[..]
    else {
        panic!("one `malformed` branch at a certificate member");
    };
    let members = malformed["properties"]["at"]["properties"]["member"]["enum"]
        .as_array()
        .expect("the member enum");
    let names: std::collections::BTreeSet<&str> = members
        .iter()
        .map(|name| name.as_str().expect("a member name"))
        .collect();
    let written: std::collections::BTreeSet<&str> = CertificateMember::ALL
        .iter()
        .map(|member| member.as_str())
        .collect();
    assert_eq!(members.len(), names.len(), "no duplicate schema member");
    fn property_names<'a>(
        schema: &'a serde_json::Value,
        names: &mut std::collections::BTreeSet<&'a str>,
    ) {
        match schema {
            serde_json::Value::Object(members) => {
                if let Some(properties) = members
                    .get("properties")
                    .and_then(serde_json::Value::as_object)
                {
                    names.extend(properties.keys().map(String::as_str));
                }
                for member in members.values() {
                    property_names(member, names);
                }
            }
            serde_json::Value::Array(members) => {
                for member in members {
                    property_names(member, names);
                }
            }
            _ => {}
        }
    }
    let mut owned = std::collections::BTreeSet::new();
    // Only certificate-owned definitions contribute member loci. References
    // into identities and domain values retain their own closed vocabularies.
    for definition in [
        "ProbabilityCertificate",
        "LegacyProbabilityCertificate",
        "ZoneCertificate",
        "CertificateIdentity",
        "DbmBound",
        "ComponentReason",
        "RefinementPart",
        "ProbabilityProductKey",
        "DelayLongRunCertificate",
        "DelayLongRunObjective",
        "DelayLongRunRealization",
        "DelayLongRunAnchor",
        "DelayLongRunValueRow",
        "DelayLongRunPolicyRow",
        "DelayLongRunAction",
        "DelayLongRunPostState",
        "DelayLongRunRawKey",
        "ProbabilityConditional",
        "RegionCornerCertificate",
        "RegionCornerObjective",
        "RegionCornerRealization",
        "RegionCornerPolicyRow",
        "RegionCornerAction",
        "RegionCornerPostState",
        "RegionCornerRawKey",
        "RegionCornerControl",
        "RegionCornerGiven",
        "RegionCornerDue",
    ] {
        let definition = schema["$defs"]
            .get(definition)
            .expect("a certificate-owned schema definition");
        property_names(definition, &mut owned);
    }
    assert_eq!(
        names, owned,
        "the locus vocabulary equals the certificates' property names"
    );
    assert_eq!(CertificateMember::ALL.len(), names.len());
    assert_eq!(written, names);
    assert!(!written.contains(&"initial"));
    for member in CertificateMember::ALL {
        assert_eq!(
            serde_json::to_value(CertificateLocus::CertificateMember(*member)).expect("a locus"),
            serde_json::json!({"member": member.as_str()})
        );
    }
}

/// FR-418 (the ordinary checker's `advancing_cycle`): a guard `y > 0` after
/// `y := 0` bounds no round away from zero, so a cycle of such guards is not
/// a time-divergent witness. In phase 0 `x <= 1 ms` is never reset there, so
/// the `ping` loop (`y > 0 ms`, reset `y`) can run for at most 1 ms in all:
/// a Zeno loop. The `go`/`tock` cycle, whose `tock` needs `x >= 1 ms`, is
/// the real divergence. Naming the `ping` loop as the witness is rejected
/// `witness-fails`; the engine's own certificate is accepted.
#[trace("FSpec-TC-371")]
#[test]
fn a_strict_guard_at_the_reset_value_is_not_an_advancing_cycle() {
    let world = strict_reset_world();
    let certificate = proved(claim(&world, ZoneCheckLimits::default(), &Cancel::new()));
    assert_verdict(
        &(verdict(&world, &certificate)),
        &(ZoneCertificateVerdict::Accepted),
    );
    check_strict_reset_witness(&world, certificate);
}

pub(crate) fn strict_reset_world() -> World {
    guarded_ping_world(false)
}

pub(crate) fn never_reset_world() -> World {
    guarded_ping_world(true)
}

fn guarded_ping_world(never_reset: bool) -> World {
    let (guard, reset) = if never_reset {
        ("self.y <= 0 ms", "x")
    } else {
        ("self.y > 0 ms", "y")
    };
    quiet(
        &["x", "y"],
        &[
            ("ping", &[reset]),
            ("go", &["phase"]),
            ("tock", &["phase", "x"]),
        ],
        "",
        DENSE,
        &format!(
            "pre Ping using v on M::Call::ping {{ self.phase = 0 and {guard} }}\n\
         post Pinged using v on M::Call::ping {{ self.{reset} = 0 ms }}\n\
         pre Go using v on M::Call::go {{ self.phase = 0 }}\n\
         post Gone using v on M::Call::go {{ self.phase = 1 }}\n\
         pre Tock using v on M::Call::tock {{ self.phase = 1 and self.x >= 1 ms }}\n\
         post Tocked using v on M::Call::tock {{ self.phase = 0 and self.x = 0 ms }}\n\
         time invariant Bounded when {{ true }} {{ self.x <= 1 ms }}\n"
        ),
    )
}

fn check_strict_reset_witness(world: &World, certificate: Certificate) {
    let ping = certificate
        .edges
        .iter()
        .position(|edge| {
            edge.from == edge.to
                && edge
                    .transition
                    .as_ref()
                    .is_some_and(|step| step.operation().contains("Call/ping\""))
        })
        .expect("a ping self-loop");
    // The witness starts at an initial node and reaches the loop by the
    // shortest path over the certificate's edges.
    let start = certificate.initials[0];
    let goal = certificate.edges[ping].from;
    let mut reach: std::collections::BTreeMap<usize, Vec<usize>> =
        std::collections::BTreeMap::new();
    reach.insert(start, Vec::new());
    let mut queue = std::collections::VecDeque::from([start]);
    while let Some(node) = queue.pop_front() {
        for (index, edge) in certificate.edges.iter().enumerate() {
            if edge.from == node && !reach.contains_key(&edge.to) {
                let mut path = reach[&node].clone();
                path.push(index);
                reach.insert(edge.to, path);
                queue.push_back(edge.to);
            }
        }
    }
    let path = reach.remove(&goal).expect("the loop is reachable");
    let mut zeno = certificate;
    zeno.admitted = Some(fsl_replay::DivergenceWitness {
        start,
        path,
        target: DivergentTarget::Cycle(vec![ping]),
    });
    match verdict(&world, &zeno) {
        ZoneCertificateVerdict::Rejected(CertificateRejection { rule, .. }) => {
            assert_eq!(rule, CertificateRule::WitnessFails);
        }
        other => panic!("a Zeno loop is not an admitted witness: {other:?}"),
    }
}

/// A `ping` step guarded by `y <= 0` resets `x` but never resets `y`.
/// Although `x <= 1 ms` permits time before the reset, the guard on `y`
/// forces every repeated `ping` step to take zero time. The cycle is not an
/// admitted time-divergent witness.
#[trace("FR-245-AC-2")]
#[test]
fn a_guard_on_a_never_reset_clock_is_not_an_advancing_cycle() {
    let world = never_reset_world();
    let certificate = proved(claim(&world, ZoneCheckLimits::default(), &Cancel::new()));
    assert_verdict(
        &(verdict(&world, &certificate)),
        &(ZoneCertificateVerdict::Accepted),
    );
    let ping = certificate
        .edges
        .iter()
        .position(|edge| {
            edge.from == edge.to
                && edge
                    .transition
                    .as_ref()
                    .is_some_and(|step| step.operation().contains("Call/ping\""))
        })
        .expect("a ping self-loop");
    let start = certificate.initials[0];
    let goal = certificate.edges[ping].from;
    let mut reach: std::collections::BTreeMap<usize, Vec<usize>> =
        std::collections::BTreeMap::new();
    reach.insert(start, Vec::new());
    let mut queue = std::collections::VecDeque::from([start]);
    while let Some(node) = queue.pop_front() {
        for (index, edge) in certificate.edges.iter().enumerate() {
            if edge.from == node && !reach.contains_key(&edge.to) {
                let mut path = reach[&node].clone();
                path.push(index);
                reach.insert(edge.to, path);
                queue.push_back(edge.to);
            }
        }
    }
    let path = reach.remove(&goal).expect("the loop is reachable");
    let mut zeno = certificate;
    zeno.admitted = Some(fsl_replay::DivergenceWitness {
        start,
        path,
        target: DivergentTarget::Cycle(vec![ping]),
    });
    match verdict(&world, &zeno) {
        ZoneCertificateVerdict::Rejected(CertificateRejection { rule, .. }) => {
            assert_eq!(rule, CertificateRule::WitnessFails);
        }
        other => panic!("a Zeno loop is not an admitted witness: {other:?}"),
    }
}

/// `alpha` (every held element's `x` at most 0) and `go` (at least 5 ms)
/// enter phase 1, which `y <= 1 ms` bounds and `tick` leaves; `work` needs
/// phase `from` and `x >= 5 ms`. `ts` declares no maximum, so every read of
/// `x` is in a quantifier family.
fn family_gate(from: u8) -> World {
    family_world(
        &["ts"],
        &["y"],
        &[
            ("alpha", &["phase", "y"]),
            ("go", &["phase", "y"]),
            ("tick", &["phase"]),
            ("work", &["phase"]),
        ],
        INFINITE,
        &format!(
            "pre Early using v on M::Call::alpha {{ self.phase = 0 and forall(e in self.ts: e.x <= 0 ms) }}\n\
             post Earlied using v on M::Call::alpha {{ self.phase = 1 and self.y = 0 ms }}\n\
             pre Late using v on M::Call::go {{ self.phase = 0 and forall(e in self.ts: e.x >= 5 ms) }}\n\
             post Lated using v on M::Call::go {{ self.phase = 1 and self.y = 0 ms }}\n\
             pre Rest using v on M::Call::tick {{ self.phase = 1 }}\n\
             post Rested using v on M::Call::tick {{ self.phase = 3 }}\n\
             pre Bad using v on M::Call::work {{ self.phase = {from} and forall(e in self.ts: e.x >= 5 ms) }}\n\
             post Badded using v on M::Call::work {{ self.phase = 2 }}\n\
             time invariant Brief when {{ self.phase = 1 }} {{ self.y <= 1 ms }}\n\
             temporal NoTwo using inf over (c: M::Call) clock \"model-steps\" on origin \
             {{ always holds(not (c.phase = 2)) }}\n"
        ),
    )
}

/// FR-245 over FR-230 "Family parts" (ADR-026 EZ-4): the checker's LU
/// bounds include the constants inside a quantifier family. `x` of each
/// element of `ts` is compared with 5 from below (`go`, `work`) and with 0
/// from above (`alpha`); with one live element at most, `x` takes the first
/// two places and `y` the third.
///
/// The property is false over `family_gate(1)`: `go` enters phase 1 with
/// `x >= 5`, where `work` is enabled. The proof of the sibling, whose `work`
/// needs phase 2, is forged for it: `go` is pointed at `alpha`'s phase-1
/// node (`x <= 1`, where `work` is disabled), which covers `go`'s successor
/// only if `x` has no bounds, and the nodes left unreached are dropped.
#[trace("TC-700", "FR-245-AC-2")]
#[trace("TC-1197", "FR-245-AC-7")]
#[test]
fn bounds_below_a_quantifier_family_constant_are_rejected() {
    let real = family_gate(1);
    assert_eq!(summary(&family_claim(&real)), "Violated");
    let sibling = family_gate(2);
    let honest = proved(family_claim(&sibling));
    let bound = |value: i64| Some(fixture_integer_value(i128::from(value)));
    assert_eq!(honest.scale, fixture_integer_value(i128::from(1_i64)));
    assert_eq!(honest.lu_bounds.lower, [bound(5), bound(5), bound(0)]);
    assert_eq!(honest.lu_bounds.upper, [bound(0), bound(0), bound(1)]);
    assert_verdict(
        &(family_verdict(&sibling, &honest)),
        &(ZoneCertificateVerdict::Accepted),
    );
    let bounds = rejected(
        CertificateRule::Malformed,
        CertificateLocus::CertificateMember(CertificateMember::Bounds),
    );

    // Node 0 is the initial node, 1 follows `alpha`, 2 follows `go`, and 3
    // and 4 follow `tick` from each.
    let step = |certificate: &Certificate, from: usize, to: usize| {
        certificate
            .edges
            .iter()
            .position(|edge| edge.from == from && edge.to == to)
            .expect("the edge")
    };
    assert_eq!(honest.nodes.len(), 5);
    let mut forged = retarget(honest, &real);
    let go = step(&forged, 0, 2);
    forged.edges[go].to = 1;
    step(&forged, 2, 4);
    let mut forged = without_node(&without_node(&forged, 4), 2);
    for place in [0, 1] {
        forged.lu_bounds.lower[place] = None;
        forged.lu_bounds.upper[place] = None;
    }
    assert_verdict(&(family_verdict(&real, &forged)), &(bounds));
    // One family bound alone, one below its constant.
    for (lower, value) in [(true, 4), (false, -1)] {
        let mut lowered = proved(family_claim(&sibling));
        let side = if lower {
            &mut lowered.lu_bounds.lower
        } else {
            &mut lowered.lu_bounds.upper
        };
        side[1] = bound(value);
        assert_verdict(&(family_verdict(&sibling, &lowered)), &(bounds));
    }
}

/// A quantifier family's live places: one clock field and two live clocks,
/// the receiver's `y` and one element's `x`.
const FAMILY_CLOCKS: std::num::NonZeroU64 = std::num::NonZeroU64::MIN.saturating_add(1);

/// [`claim`] over a timed subject of at most [`FAMILY_CLOCKS`] live clocks.
fn family_claim(world: &World) -> Outcome {
    claim_within(world, FAMILY_CLOCKS)
}

/// The core's verdict on `certificate` for `world`'s clause under
/// [`FAMILY_CLOCKS`].
fn family_verdict(world: &World, certificate: &Certificate) -> ZoneCertificateVerdict {
    verdict_within(world, FAMILY_CLOCKS, certificate)
}
