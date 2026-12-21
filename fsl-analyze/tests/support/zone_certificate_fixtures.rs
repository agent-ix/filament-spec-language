// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fixtures of the zone_certificate tests that other binaries use. A binary that does not hold those tests loads this file as `crate::zone_certificate`.

use crate::timed_world::World;
use crate::zone_search::check;
use crate::zone_search::Certificate;
use crate::zone_search::Outcome;
use crate::zone_search::SUBJECT;
use fsl_analyze::zone_check::ZoneCheckLimits;
use fsl_analyze::zone_check::ZoneCheckOutcome;
use fsl_eval::simulation::model::TimedSystem;
use fsl_replay::CertificateCheckLimits;
use fsl_replay::CertificateLocus;
use fsl_replay::CertificateRejection;
use fsl_replay::CertificateRule;
use fsl_replay::IncompleteCause;
use fsl_replay::ZoneCertificateVerdict;
use fsl_route::deadlock::ItemObligation;
use fsl_route::deadlock::ObligationKind;

pub(crate) fn verdict(
    world: &crate::timed_world::World,
    certificate: &impl crate::zone_search::Checkable,
) -> ZoneCertificateVerdict {
    check(world, certificate, CertificateCheckLimits::default()).expect("the check runs")
}

pub(crate) fn rejected(rule: CertificateRule, at: CertificateLocus) -> ZoneCertificateVerdict {
    ZoneCertificateVerdict::Rejected(CertificateRejection { rule, at })
}

/// Compare the complete native fields used by these concrete zone-check controls.
pub(crate) fn assert_verdict(actual: &ZoneCertificateVerdict, expected: &ZoneCertificateVerdict) {
    match (actual, expected) {
        (ZoneCertificateVerdict::Accepted, ZoneCertificateVerdict::Accepted) => {}
        (ZoneCertificateVerdict::Rejected(actual), ZoneCertificateVerdict::Rejected(expected)) => {
            assert_eq!(actual.rule, expected.rule);
            match (&actual.at, &expected.at) {
                (CertificateLocus::ZoneNode { node }, CertificateLocus::ZoneNode { node: expected }) => assert_eq!(node, expected),
                (CertificateLocus::ZoneComponent { component }, CertificateLocus::ZoneComponent { component: expected }) => assert_eq!(component, expected),
                (CertificateLocus::ZoneEdge { edge, verdict }, CertificateLocus::ZoneEdge { edge: expected, verdict: expected_verdict }) => {
                    assert_eq!(edge, expected);
                    assert!(verdict.is_none() && expected_verdict.is_none(), "zone fixture expects no step verdict");
                }
                (CertificateLocus::CertificateMember(member), CertificateLocus::CertificateMember(expected)) => assert_eq!(member, expected),
                (CertificateLocus::NonZenoMember, CertificateLocus::NonZenoMember) => {}
                (CertificateLocus::ModelState(key), CertificateLocus::ModelState(expected)) => assert_eq!(key, expected),
                (CertificateLocus::Entry { index }, CertificateLocus::Entry { index: expected }) => assert_eq!(index, expected),
                _ => panic!("the concrete zone locus fields differ or require an explicit fixture oracle: {:?}, {:?}", actual.at, expected.at),
            }
        }
        (ZoneCertificateVerdict::Stopped(IncompleteCause::LimitReached { limit, value, required }),
         ZoneCertificateVerdict::Stopped(IncompleteCause::LimitReached { limit: expected_limit, value: expected_value, required: expected_required })) => {
            assert_eq!(limit, expected_limit);
            assert_eq!(value, expected_value);
            assert_eq!(required, expected_required);
        }
        (ZoneCertificateVerdict::Stopped(IncompleteCause::ResourceExhausted), ZoneCertificateVerdict::Stopped(IncompleteCause::ResourceExhausted)) => {}
        (ZoneCertificateVerdict::Stopped(IncompleteCause::Cancelled { source }), ZoneCertificateVerdict::Stopped(IncompleteCause::Cancelled { source: expected })) => assert_eq!(source, expected),
        _ => panic!("the concrete zone verdict fields differ or require an explicit fixture oracle: {actual:?}, {expected:?}"),
    }
}

pub(crate) fn node(index: usize) -> CertificateLocus {
    CertificateLocus::ZoneNode {
        node: u64::try_from(index).expect("a small index"),
    }
}

pub(crate) fn summary(outcome: &Outcome) -> &'static str {
    match outcome {
        ZoneCheckOutcome::Holds { .. } => "Holds",
        ZoneCheckOutcome::HoldsReduced { .. } => "HoldsReduced",
        ZoneCheckOutcome::Reduction { .. } => "Reduction",
        ZoneCheckOutcome::Violated { .. } => "Violated",
        ZoneCheckOutcome::Undecided { .. } => "Undecided",
        ZoneCheckOutcome::Stopped { .. } => "Stopped",
    }
}

/// [`claim`] over a timed subject of at most `max_clocks` live clocks.
pub(crate) fn claim_within(world: &World, max_clocks: std::num::NonZeroU64) -> Outcome {
    let system = world.system();
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let timed =
        TimedSystem::with_max_clocks(&system, "M", max_clocks, &exec).expect("a timed subject");
    let node = &world.package.checked().temporal_clauses()[0];
    let letters = system.clause_letters(node, &exec).expect("letters");
    fsl_analyze::zone_check::check_timed_model(
        fsl_analyze::zone_check::ZoneCheckRequest {
            subject: &timed,
            item: fsl_analyze::zone_check::ZoneCheckItem::Clause {
                clause: node.clause(),
                letters: &letters,
            },
            obligation: ItemObligation {
                subject: serde_json::Value::String(SUBJECT.to_owned()),
                kind: ObligationKind::Authored(fsl_replay::node_occurrence(node)),
                reductions: fsl_route::reductions::ObligationReductions::default(),
            },
            limits: ZoneCheckLimits::default(),
            reductions: &fsl_route::reductions::Reductions::default(),
        },
        &mut exec,
    )
    .expect("EN-6 takes the claim")
}

/// The core's verdict on `certificate` for `world`'s clause over at most
/// `max_clocks` live clocks.
pub(crate) fn verdict_within(
    world: &World,
    max_clocks: std::num::NonZeroU64,
    certificate: &impl crate::zone_search::Checkable,
) -> ZoneCertificateVerdict {
    let certificate = &certificate.checked();
    let node = &world.package.checked().temporal_clauses()[0];
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    fsl_replay::check_zone_certificate(
        fsl_replay::ZoneCertificateRequest {
            identity: world.system().identity_limits(),
            subject: fsl_replay::checked_subject(&(world.request()), Vec::new())
                .expect("the zone subject names its package"),
            package_provision: Ok(Some(&crate::timed_world::package_provision(
                &world.package,
                world.request().limits.emit,
            ))),
            model: "M",
            max_clocks,
            item: fsl_replay::CertifiedItem::Clause {
                claim: fsl_replay::node_occurrence(node),
            },
        },
        &certificate.obligation,
        certificate,
        CertificateCheckLimits::default(),
        &mut exec,
    )
    .expect("the check runs")
}
