// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051 tests of the checker subject's methods (QSL-3501): each check
//! entry reached through `ProbabilityCheckSubject` gives its rule's result on
//! both the source route (`from_checked`) and the package route
//! (`from_package`). Expected rules come from the specification and the
//! fixtures' own claims, never from this checker's output.
use super::cyclic_mdp_certificate::world as mdp_world;
use super::cyclic_reward_certificate::model as reward_model;
use super::long_run_certificate::{availability, produce};
use crate::long_run_support::limits;
use crate::prob_world::{self, World};
use filament_exact::{Cancel, CancelCause, WorkScope};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_analyze::analyze::claim_identity;
use fsl_foundation::Setting;
use fsl_package::ObligationIdentity;
use fsl_replay::{
    BoundedFairProbabilityPhase, CertificateRole, CyclicMdpProbabilityPhase,
    ExactProbabilityCertificate, ExactProbabilityCertificateCheck, ExactProbabilityGraphError,
    LongRunProbabilityPhase, PhaseProbe, ProbabilityDocumentError, RewardProbabilityPhase,
};
use ix_trace_rs::trace;

const EXACT: &str = "probabilistic Likely using inf on M over (m: M::Msg) under every scheduler on origin { probability >= 0.95 [ eventually holds(m.delivered) ] }\n";

const FAIR: &str = "probabilistic Likely using ev on M over (m: M::Msg) under every scheduler fair weak Msg::send_a fair strong each Msg::send_b on origin { probability >= 0.95 [ eventually[0,2] holds(m.delivered) ] }\n";

fn accepted(check: &Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError>) -> bool {
    matches!(check, Ok(ExactProbabilityCertificateCheck::Accepted(_)))
}

/// The identity the checker derives from `name`'s claim among the claims the
/// route's subject binds: each route names its claims by its own node.
/// The package route reads only exact eventuality claims (the other forms are
/// pending package forms), so it holds no claim of any other form: assert that
/// and tell the caller to skip the route.
pub(crate) fn package_route_lacks(
    route: &str,
    claims: &[fsl_semantics::check::CheckedProbabilisticClaim],
    name: &str,
) -> bool {
    if route != "package" {
        return false;
    }
    assert!(
        claims.iter().all(|claim| claim.name != name),
        "the package route does not read the claim {name}"
    );
    true
}

pub(crate) fn route_item(
    claim: &fsl_semantics::check::CheckedProbabilisticClaim,
) -> ObligationIdentity {
    claim_identity(claim).expect("the claim's identity")
}

fn wrong_ordinal(item: &ObligationIdentity) -> ObligationIdentity {
    ObligationIdentity::new(item.node().clone(), None, item.ordinal() + 1)
}

#[trace("FR-1051-AC-24")]
#[test]
fn the_document_entries_accept_the_claims_own_certificate_and_refuse_a_wrong_ordinal() {
    let world = World::new(&prob_world::link(EXACT));
    let twin = World::new(&prob_world::link(EXACT));
    let foreign = twin.package.graph().probabilistic_model().claims();
    let bytes = produce(&world, "Likely");
    let name = "Likely";
    let work = WorkScope::new(prob_world::UNLIMITED);
    world.on_both_routes(|route, subject, claims| {
        let item = route_item(world.claim(name));
        let item = &item;
        let cancel = Cancel::new();
        assert!(
            accepted(&subject.check_document(claims, item, &bytes, limits(), &cancel)),
            "{route}: check_document accepts the claim's own certificate"
        );
        assert!(
            accepted(&subject.check_document_as(
                claims,
                item,
                &bytes,
                CertificateRole::Claim,
                limits(),
                &cancel
            )),
            "{route}: check_document_as accepts it as a claim certificate"
        );
        assert!(
            accepted(&subject.check_document_as_with_work_scope(
                claims,
                item,
                &bytes,
                CertificateRole::Claim,
                limits(),
                &cancel,
                &work
            )),
            "{route}: the work-scoped entry accepts it"
        );
        let wrong = wrong_ordinal(item);
        assert_eq!(
            subject.check_document(claims, &wrong, &bytes, limits(), &cancel),
            Err(ProbabilityDocumentError::IdentityMismatch),
            "{route}: a wrong ordinal is an identity mismatch"
        );
        assert_eq!(
            subject.check_document(foreign, item, &bytes, limits(), &cancel),
            Err(ProbabilityDocumentError::IdentityMismatch),
            "{route}: an equal claim list checked separately is another list"
        );
        assert_eq!(
            subject.check_document_as(
                foreign,
                item,
                &bytes,
                CertificateRole::Claim,
                limits(),
                &cancel
            ),
            Err(ProbabilityDocumentError::IdentityMismatch),
            "{route}: check_document_as refuses another list"
        );
        assert_eq!(
            subject.check_document_as_with_work_scope(
                foreign,
                item,
                &bytes,
                CertificateRole::Claim,
                limits(),
                &cancel,
                &work
            ),
            Err(ProbabilityDocumentError::IdentityMismatch),
            "{route}: the work-scoped entry refuses another list"
        );
        assert!(
            subject.instancing(claims, item, &cancel).is_ok(),
            "{route}: the subject's own list binds for instancing"
        );
        assert!(
            matches!(
                subject.instancing(foreign, item, &cancel),
                Err(ProbabilityDocumentError::IdentityMismatch)
            ),
            "{route}: instancing refuses another list"
        );
        assert_eq!(
            subject.check_timed_chain_refutation(foreign, item, &bytes, limits(), &cancel, None),
            Err(ProbabilityDocumentError::IdentityMismatch),
            "{route}: the chain check refuses another list"
        );
        assert!(
            matches!(
                subject.reproduce_timed_chain_refutation(
                    foreign,
                    item,
                    &bytes,
                    limits(),
                    &cancel,
                    None
                ),
                Err(ProbabilityDocumentError::IdentityMismatch)
            ),
            "{route}: the chain reproduction refuses another list"
        );
    });
}

#[trace("FR-1051-AC-24", "FR-201-AC-30")]
#[test]
fn the_long_run_entries_observe_every_phase_and_keep_the_identity_limit() {
    let world = availability();
    let twin = availability();
    let foreign = twin.package.graph().probabilistic_model().claims();
    let bytes = produce(&world, "Lower");
    let name = "Lower";
    world.on_both_routes(|route, subject, claims| {
        let item = route_item(world.claim(name));
        let item = &item;
        assert_eq!(
            subject.check_long_run_observing(
                foreign,
                item,
                &bytes,
                limits(),
                &Cancel::new(),
                &mut PhaseProbe::watching(),
            ),
            Err(ProbabilityDocumentError::IdentityMismatch),
            "{route}: the long-run entry refuses another list"
        );
        assert_eq!(
            subject.check_long_run_with_identity(
                foreign,
                item,
                &bytes,
                limits(),
                IdentityLimits::default(),
                &Cancel::new(),
            ),
            Err(ProbabilityDocumentError::IdentityMismatch),
            "{route}: the identity-limited long-run entry refuses another list"
        );
        if package_route_lacks(route, claims, name) {
            return;
        }
        for phase in [
            LongRunProbabilityPhase::Admission,
            LongRunProbabilityPhase::Key,
            LongRunProbabilityPhase::Predicate,
            LongRunProbabilityPhase::Workload,
            LongRunProbabilityPhase::Components,
            LongRunProbabilityPhase::Membership,
            LongRunProbabilityPhase::Arithmetic,
        ] {
            let mut watch = PhaseProbe::watching();
            let control = subject.check_long_run_observing(
                claims,
                item,
                &bytes,
                limits(),
                &Cancel::new(),
                &mut watch,
            );
            assert!(accepted(&control), "{route}: {phase:?}");
            assert!(watch.has_reached(phase), "{route}: reached {phase:?}");
            for cause in [CancelCause::Requested, CancelCause::Deadline] {
                let mut stop = PhaseProbe::stopping_at(phase, cause);
                let stopped = subject.check_long_run_observing(
                    claims,
                    item,
                    &bytes,
                    limits(),
                    &Cancel::new(),
                    &mut stop,
                );
                assert_eq!(
                    stopped,
                    Err(ProbabilityDocumentError::Cancelled(cause)),
                    "{route}: stop at {phase:?}"
                );
            }
        }
        let error = subject
            .check_long_run_with_identity(
                claims,
                item,
                &bytes,
                limits(),
                IdentityLimits { input_bytes: 0 },
                &Cancel::new(),
            )
            .unwrap_err();
        let ProbabilityDocumentError::KeyEncoding(fsl_eval::simulation::EncodingRefusal::Limit(
            exceeded,
        )) = error
        else {
            panic!("{route}: expected the identity-input refusal, got {error:?}")
        };
        assert_eq!(exceeded.setting(), Setting::IdentityInputBytes);
        assert_eq!(exceeded.configured_bound(), 0);
    });
}

#[trace("FR-1051-AC-24", "FR-201-AC-47")]
#[test]
fn the_bounded_fair_entry_observes_each_stage_and_stops_at_it() {
    let world = World::new(&prob_world::link(FAIR));
    let twin = World::new(&prob_world::link(FAIR));
    let foreign = twin.package.graph().probabilistic_model().claims();
    let bytes = produce(&world, "Likely");
    let name = "Likely";
    world.on_both_routes(|route, subject, claims| {
        let item = route_item(world.claim(name));
        let item = &item;
        assert_eq!(
            subject.check_bounded_fair_observing(
                foreign,
                item,
                &bytes,
                limits(),
                &Cancel::new(),
                &mut PhaseProbe::watching(),
            ),
            Err(ProbabilityDocumentError::IdentityMismatch),
            "{route}: the bounded-fair entry refuses another list"
        );
        if package_route_lacks(route, claims, name) {
            return;
        }
        for phase in [
            BoundedFairProbabilityPhase::Intake,
            BoundedFairProbabilityPhase::Declaration,
            BoundedFairProbabilityPhase::Metadata,
            BoundedFairProbabilityPhase::Graph,
            BoundedFairProbabilityPhase::Equality,
        ] {
            let mut watch = PhaseProbe::watching();
            let control = subject.check_bounded_fair_observing(
                claims,
                item,
                &bytes,
                limits(),
                &Cancel::new(),
                &mut watch,
            );
            assert!(accepted(&control), "{route}: {phase:?}");
            assert!(watch.has_reached(phase), "{route}: reached {phase:?}");
            let mut stop = PhaseProbe::stopping_at(phase, CancelCause::Requested);
            assert_eq!(
                subject.check_bounded_fair_observing(
                    claims,
                    item,
                    &bytes,
                    limits(),
                    &Cancel::new(),
                    &mut stop
                ),
                Err(ProbabilityDocumentError::Cancelled(CancelCause::Requested)),
                "{route}: stop at {phase:?}"
            );
        }
    });
}

#[trace("FR-1051-AC-24", "FR-201-AC-42")]
#[test]
fn the_cyclic_mdp_entries_observe_passes_and_keep_the_identity_limit() {
    let world = mdp_world(">=", "x.phase = 1");
    let twin = mdp_world(">=", "x.phase = 1");
    let foreign = twin.package.graph().probabilistic_model().claims();
    let bytes = produce(&world, "Likely");
    let name = "Likely";
    world.on_both_routes(|route, subject, claims| {
        let item = route_item(world.claim(name));
        let item = &item;
        assert_eq!(
            subject.check_cyclic_mdp_observing(
                foreign,
                item,
                &bytes,
                limits(),
                &Cancel::new(),
                &mut PhaseProbe::watching(),
            ),
            Err(ProbabilityDocumentError::IdentityMismatch),
            "{route}: the cyclic MDP entry refuses another list"
        );
        assert_eq!(
            subject.check_cyclic_mdp_with_identity(
                foreign,
                item,
                &bytes,
                limits(),
                &Cancel::new(),
                IdentityLimits::default(),
            ),
            Err(ProbabilityDocumentError::IdentityMismatch),
            "{route}: the identity-limited cyclic MDP entry refuses another list"
        );
        for phase in [
            CyclicMdpProbabilityPhase::OriginalAdmission,
            CyclicMdpProbabilityPhase::StoppedGraph,
            CyclicMdpProbabilityPhase::Rows,
            CyclicMdpProbabilityPhase::ActionSums,
            CyclicMdpProbabilityPhase::Progress,
        ] {
            let mut watch = PhaseProbe::watching();
            let control = subject.check_cyclic_mdp_observing(
                claims,
                item,
                &bytes,
                limits(),
                &Cancel::new(),
                &mut watch,
            );
            assert!(accepted(&control), "{route}: {phase:?}");
            assert!(watch.has_reached(phase), "{route}: reached {phase:?}");
            let mut stop = PhaseProbe::stopping_at(phase, CancelCause::Deadline);
            assert_eq!(
                subject.check_cyclic_mdp_observing(
                    claims,
                    item,
                    &bytes,
                    limits(),
                    &Cancel::new(),
                    &mut stop
                ),
                Err(ProbabilityDocumentError::Cancelled(CancelCause::Deadline)),
                "{route}: stop at {phase:?}"
            );
        }
        let error = subject
            .check_cyclic_mdp_with_identity(
                claims,
                item,
                &bytes,
                limits(),
                &Cancel::new(),
                IdentityLimits { input_bytes: 0 },
            )
            .unwrap_err();
        assert!(
            matches!(
                error,
                ProbabilityDocumentError::KeyEncoding(
                    fsl_eval::simulation::EncodingRefusal::Limit(_)
                )
            ),
            "{route}: the identity-input limit refuses: {error:?}"
        );
    });
}

#[trace("FR-1051-AC-24", "FR-201-AC-35")]
#[test]
fn the_cyclic_reward_entry_observes_passes_and_stops_at_them() {
    let world = World::new(&reward_model(
        "if done then 3 else 1",
        0,
        "x.phase = 1",
        "<= 4",
        true,
    ));
    let twin = World::new(&reward_model(
        "if done then 3 else 1",
        0,
        "x.phase = 1",
        "<= 4",
        true,
    ));
    let foreign = twin.package.graph().probabilistic_model().claims();
    let bytes = produce(&world, "Cost");
    let name = "Cost";
    world.on_both_routes(|route, subject, claims| {
        let item = route_item(world.claim(name));
        let item = &item;
        assert_eq!(
            subject.check_cyclic_reward_observing(
                foreign,
                item,
                &bytes,
                limits(),
                &Cancel::new(),
                &mut PhaseProbe::watching(),
            ),
            Err(ProbabilityDocumentError::IdentityMismatch),
            "{route}: the cyclic reward entry refuses another list"
        );
        if package_route_lacks(route, claims, name) {
            return;
        }
        for phase in [
            RewardProbabilityPhase::Unit,
            RewardProbabilityPhase::Original,
            RewardProbabilityPhase::Key,
            RewardProbabilityPhase::Stopped,
            RewardProbabilityPhase::Predicate,
            RewardProbabilityPhase::Draw,
            RewardProbabilityPhase::Reward,
            RewardProbabilityPhase::Ranks,
            RewardProbabilityPhase::Progress,
            RewardProbabilityPhase::Arithmetic,
        ] {
            let mut watch = PhaseProbe::watching();
            let control = subject.check_cyclic_reward_observing(
                claims,
                item,
                &bytes,
                limits(),
                &Cancel::new(),
                &mut watch,
            );
            assert!(accepted(&control), "{route}: {phase:?}");
            assert!(watch.has_reached(phase), "{route}: reached {phase:?}");
            let mut stop = PhaseProbe::stopping_at(phase, CancelCause::Requested);
            assert_eq!(
                subject.check_cyclic_reward_observing(
                    claims,
                    item,
                    &bytes,
                    limits(),
                    &Cancel::new(),
                    &mut stop
                ),
                Err(ProbabilityDocumentError::Cancelled(CancelCause::Requested)),
                "{route}: stop at {phase:?}"
            );
        }
    });
}

#[trace("FR-1051-AC-24")]
#[test]
fn reachability_over_no_instances_is_no_instance_on_both_routes() {
    let world = World::with_objects(&prob_world::link(EXACT), &[]);
    let twin = World::with_objects(&prob_world::link(EXACT), &[]);
    let foreign = twin.package.graph().probabilistic_model().claims();
    let item = {
        let occurrence = world
            .claim("Likely")
            .occurrence()
            .expect("a package identity");
        ObligationIdentity::new(occurrence.node().clone(), None, 0)
    };
    world.on_both_routes(|route, subject, claims| {
        assert_eq!(
            subject.check_exact_reachability(
                claims,
                &item,
                &ExactProbabilityCertificate { values: Vec::new() },
                1_000,
                1_000,
                &Cancel::new()
            ),
            Ok(ExactProbabilityCertificateCheck::NoInstance),
            "{route}: an empty over-population is no instance"
        );
        assert_eq!(
            subject.check_exact_reachability(
                foreign,
                &item,
                &ExactProbabilityCertificate { values: Vec::new() },
                1_000,
                1_000,
                &Cancel::new()
            ),
            Err(ExactProbabilityGraphError::ClaimNotBound),
            "{route}: an equal claim list checked separately is another list"
        );
    });
}
