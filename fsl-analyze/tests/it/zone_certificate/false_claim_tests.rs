// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051 seed QSL-3478 (R-27 `always possible`, R-28 `unique path`): over
//! two clocks in dense time, `first` at 1/2 ms leaves a state from which no
//! run reaches phase 2, so both claims are false. The definitional
//! reference decides that by its own region quotient, the analysis does not
//! settle either claim `proved`. For `always possible` a certificate whose
//! `ef_nodes` say the trapped state reaches phase 2 is rejected by the check
//! entry (a forgery). For `unique path` the certificate has nothing to forge:
//! the check entry decides the claim violated.
//!
//! The model is data-free in its clock clauses (the reference reads no data
//! predicate): `first` runs while `y < 1 ms` and resets `x`; `zero` needs
//! `y >= 2 ms` and `x >= 2 ms`; `one` needs `y >= 2 ms` and `x <= 1 ms`;
//! `y <= 2 ms` always. After `first` at `t`, `x = 2 - t` when `y = 2`, so for
//! `t` in (0, 1) neither `zero` (needs `t = 0`) nor `one` (needs `t >= 1`)
//! is enabled, and a later `first` at `t'` in [`t`, 1) leaves the same trap.

use filament_checked::model::state_graph::{StateGraphForm, StateGraphFormView};
use filament_exact::{Rational, ValueType};
use fsl_eval::simulation::model::{TimedSystem, DEFAULT_MAX_CLOCKS};
use fsl_replay::{
    check_state_graph_certificate, CertificateCheckLimits, CertifiedItem,
    StateGraphCertificateDecision, StateGraphCertificateForm, ZoneCertificateRequest,
    ZoneCertificateVerdict,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, prelude::*};
use fsl_route::deadlock::{ItemObligation, ObligationKind};

use ix_trace_rs::trace;

const TIMED: &str = "profile tt = \"filament.temporal.timed/v1\";\n";
const CLAIMS: &str = "always possible Done using v over (c: M::Call) { c.phase >= 2 }\n\
    unique path OnlyWay using v over (c: M::Call) from (c.phase = 1) to (c.phase >= 2);\n\
    possible ReachThree using v over (c: M::Call) { c.phase = 3 }\n";

fn rational(numerator: i64, denominator: i64) -> Rational {
    fixture_rational(numerator, denominator)
}

pub(super) fn fixture_declared_type(
    object: &filament_exact::EffectiveId,
) -> filament_exact::EffectiveId {
    let owner = object
        .checked_owner_effective_type(fixture_bounds(), fixture_storage())
        .unwrap_or_else(|stop| std::panic::panic_any(stop));
    filament_exact::EffectiveId::construct(
        owner.as_ref(),
        object.original().clone(),
        fixture_bounds(),
        fixture_storage(),
    )
    .unwrap_or_else(|stop| std::panic::panic_any(stop))
}

fn world() -> crate::timed_world::World {
    let body = format!(
        "{}\
         pre First using v on M::Call::first {{ self.y < 1 ms }}\n\
         post FirstDone using v on M::Call::first {{ self.phase = 1 and self.x = 0 ms }}\n\
         pre Zero using v on M::Call::zero {{ self.y >= 2 ms and self.x >= 2 ms }}\n\
         post ZeroDone using v on M::Call::zero {{ self.phase = 2 }}\n\
         pre One using v on M::Call::one {{ self.y >= 2 ms and self.x <= 1 ms }}\n\
         post OneDone using v on M::Call::one {{ self.phase = 3 }}\n\
         time invariant Cap when {{ true }} {{ self.y <= 2 ms }}\n\
         {CLAIMS}",
        crate::timed_world::DENSE
    );
    let document = crate::timed_world::document(
        &["x", "y"],
        &[
            ("first", &["phase", "x"]),
            ("zero", &["phase"]),
            ("one", &["phase"]),
        ],
    );
    crate::timed_world::world(&document, TIMED, &body)
}

/// Seed QSL-3478, reference half: from both clocks at zero
/// the reference's region quotient reaches an enabled `zero`, and after
/// `first` at 1/2 ms (clocks `x = 0`, `y = 1/2`) it reaches none.
#[trace("FR-1051-AC-17")]
#[test]
fn seed_qsl_3478_the_reference_region_quotient_finds_the_trap() {
    let world = world();
    let timed = &world.package.checked().timed_models()[0];
    let start = fsl_definitional_reference::ReferenceClockState::new(
        timed,
        vec![rational(0, 1), rational(0, 1)],
    )
    .expect("both clocks start at zero");
    let operations = ["first", "zero", "one"];
    let targets = ["zero", "one"];
    assert!(
        start
            .can_enable_eventually(timed, &operations, &targets, 2)
            .expect("the reference decides the initial state"),
        "waiting to y = 2 with x = 2 enables zero"
    );
    let trapped = start
        .fire(timed, &rational(1, 2), "first")
        .expect("the reference fires first")
        .expect("first is enabled at 1/2 ms");
    assert_eq!(trapped.values(), &[rational(0, 1), rational(1, 2)]);
    assert!(
        !trapped
            .can_enable_eventually(timed, &operations, &targets, 2)
            .expect("the reference decides the trapped state"),
        "from x = 0, y = 1/2 no delay or later first enables zero or one"
    );
}

/// The analysis decision for `claim_name`, the forged certificate's check and
/// the honest certificate's check, for `claim_name`'s form.
struct Settled {
    refuted: bool,
    forged: (
        ZoneCertificateVerdict,
        Option<StateGraphCertificateDecision>,
    ),
    honest: (
        ZoneCertificateVerdict,
        Option<StateGraphCertificateDecision>,
    ),
}

fn settle(claim_name: &str) -> Settled {
    let world = world();
    let system = world.system();
    let root = crate::route::TestRoot::new();
    let exec = root.exec();
    let timed = TimedSystem::with_max_clocks(&system, "M", DEFAULT_MAX_CLOCKS, &exec)
        .expect("the fixture admits the timed model");
    let claim = world
        .package
        .checked()
        .state_graph_claims()
        .iter()
        .find(|claim| claim.name() == claim_name)
        .expect("the named authored state-graph claim");
    let occurrence = claim
        .occurrence()
        .expect("authored state-graph occurrence")
        .clone();
    let parameter = claim.over().expect("the claim binds its call object");
    let instance = system
        .instances(
            &ValueType::Reference(fixture_declared_type(parameter.object())),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the fixture's call instance")
        .into_iter()
        .next()
        .expect("one call instance");
    let over = system
        .written_reference(
            fixture_declared_type(parameter.object()),
            &instance,
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the call reference fits")
        .expect("the written call reference");
    let graph = fsl_engine_zone::zone_check::explore_timed_state_graph(
        &timed,
        fsl_engine_zone::zone_check::ZoneCheckLimits::default(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the timed state graph is explored");
    let decision = fsl_engine_zone::zone_check::decide_timed_state_graph(
        &timed,
        &graph,
        claim,
        Some(&over),
        fsl_engine_zone::zone_check::ZoneCheckLimits::default(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the timed state graph claim is decided");
    let (refuted, honest_nodes) = match decision {
        fsl_engine_zone::zone_check::TimedStateGraphDecision::Refuted { ef_nodes, .. } => {
            (true, ef_nodes)
        }
        _ => (false, Vec::new()),
    };
    let form = match claim.form().view() {
        StateGraphFormView::AlwaysPossible { .. } => StateGraphCertificateForm::AlwaysPossible,
        StateGraphFormView::UniquePath { .. } => StateGraphCertificateForm::UniquePath,
        StateGraphFormView::Possible { .. } => StateGraphCertificateForm::Possible,
    };
    let obligation = ItemObligation {
        subject: (),
        kind: ObligationKind::StateGraphAuthored(occurrence),
        reductions: Default::default(),
    };
    let check = |ef_nodes: &[usize]| {
        let certificate = fsl_engine_zone::zone_check::state_graph_certificate(
            &timed,
            &graph,
            obligation.clone(),
            form,
            ef_nodes,
            &exec,
        )
        .expect("the typed zone certificate is built");
        check_state_graph_certificate(
            ZoneCertificateRequest {
                identity: world.system().identity_limits(),
                subject: fsl_replay::checked_subject(&(world.request()), Vec::new())
                    .expect("the zone subject names its package"),
                package_provision: Ok(Some(&crate::timed_world::package_provision(
                    &world.package,
                    world.request().limits.emit,
                ))),
                model: "M",
                max_clocks: DEFAULT_MAX_CLOCKS,
                item: CertifiedItem::StateGraph {
                    claim,
                    over: Some(&over),
                },
            },
            &obligation,
            &fsl_replay::read_stored_certificate(&certificate, &exec).expect("a matrix"),
            CertificateCheckLimits::default(),
            &mut crate::route::TestRoot::new().exec(),
        )
        .map(|checked| checked.into_observations())
        .unwrap_or_else(|error| panic!("the check entry did not decide the certificate: {error:?}"))
    };
    // The forgery: every reachable node is claimed to reach phase 2.
    let every_node: Vec<usize> = (0..graph.nodes.len()).collect();
    Settled {
        refuted,
        forged: check(&every_node),
        honest: check(&honest_nodes),
    }
}

/// Seed QSL-3478, R-27 checker half: the analysis refutes
/// `always possible Done`, a certificate whose `ef_nodes` name every node
/// (the trapped one included) is rejected by the check entry, and the honest
/// certificate decides the claim violated, never holds.
#[trace("FR-1051-AC-17")]
#[test]
fn seed_qsl_3478_always_possible_forgery_is_rejected() {
    let settled = settle("Done");
    assert!(settled.refuted, "the analysis refutes the claim");
    let (verdict, _) = &settled.forged;
    let ZoneCertificateVerdict::Rejected(rejection) = verdict else {
        panic!("the forged certificate was not rejected: {verdict:?}");
    };
    assert_eq!(
        rejection.rule,
        fsl_replay::CertificateRule::RankBroken,
        "{rejection:?}"
    );
    assert_eq!(
        settled.honest.1,
        Some(StateGraphCertificateDecision::Violated),
        "{:?}",
        settled.honest
    );
}

/// Seed QSL-3478, R-28: the analysis refutes `unique path OnlyWay`, and the
/// check entry, given the certificate of the real closed graph, decides the
/// claim violated. This is not a forgery: a `UniquePath` certificate carries
/// no `ef_nodes`, so the certificate here is the only one there is and the
/// checker's decision does not depend on anything it claims.
#[trace("FR-1051-AC-17")]
#[test]
fn seed_qsl_3478_unique_path_is_decided_violated() {
    let settled = settle("OnlyWay");
    assert!(settled.refuted, "the analysis refutes the claim");
    assert_eq!(
        settled.forged.1,
        Some(StateGraphCertificateDecision::Violated),
        "{:?}",
        settled.forged
    );
}

/// The reference refuses a model whose bounds exceed the maximum constant it
/// was given, by name, instead of merging regions.
#[test]
fn seed_qsl_3478_the_reference_refuses_a_bound_above_the_maximum_constant() {
    let world = world();
    let timed = &world.package.checked().timed_models()[0];
    let start = fsl_definitional_reference::ReferenceClockState::new(
        timed,
        vec![rational(0, 1), rational(0, 1)],
    )
    .expect("both clocks start at zero");
    let refusal = start
        .can_enable_eventually(timed, &["first", "zero", "one"], &["zero", "one"], 1)
        .expect_err("the model's bound 2 exceeds the maximum constant 1");
    assert_eq!(
        refusal.construct,
        "clock bound above the maximum constant of the region quotient"
    );
}

/// A clock above the maximum constant is its own region: from x = 3, y = 3
/// the cap `y <= 2` already fails, so nothing is enabled.
#[test]
fn seed_qsl_3478_the_reference_decides_clocks_above_the_maximum_constant() {
    let world = world();
    let timed = &world.package.checked().timed_models()[0];
    let beyond = fsl_definitional_reference::ReferenceClockState::new(
        timed,
        vec![rational(3, 1), rational(3, 1)],
    )
    .expect("both clocks start above the maximum constant");
    assert!(!beyond
        .can_enable_eventually(timed, &["first", "zero", "one"], &["zero", "one"], 2)
        .expect("the reference decides the state above the constant"));
}

/// R-26, `possible` (not a forgery): the claim `possible ReachThree { c.phase = 3 }`
/// over the same model is false. Phase 3 is entered only by `one`, which needs
/// `y >= 2 ms` and `x <= 1 ms`. Each `first` runs at `y = t < 1 ms` and resets
/// `x`, so when `y` reaches 2 ms `x = 2 - t > 1 ms`; with no `first`,
/// `x = y = 2 ms`. So `one` is never enabled and no state of phase 3 is
/// reachable. The analysis refutes the claim. A `possible` certificate keeps
/// no `ef_nodes` (only `always possible` does), so naming every node changes
/// nothing: the certificate is the producer's own, and the check entry decides
/// the claim violated (it rejects the certificate `InitialMissing`: no
/// initial node reaches phase 3). This is the R-28 situation and is recorded
/// as not a forgery.
#[test]
fn r26_possible_certificate_of_the_refuted_claim_is_decided_violated() {
    let settled = settle("ReachThree");
    assert!(settled.refuted, "the analysis refutes the claim");
    assert_eq!(
        settled.honest.1,
        Some(StateGraphCertificateDecision::Violated),
        "{:?}",
        settled.honest
    );
}
