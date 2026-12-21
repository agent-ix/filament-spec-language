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
use crate::route::TestRoot;
use filament_exact::CancelCause;
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_analyze::analyze::claim_identity;
use fsl_foundation::Setting;
use fsl_package::ObligationIdentity;
use fsl_replay::{
    BoundedFairProbabilityPhase, CertificateRole, CyclicMdpProbabilityPhase,
    ExactProbabilityCertificate, ExactProbabilityCertificateCheck, ExactProbabilityGraphError,
    LongRunProbabilityPhase, PhaseProbe, ProbabilityDocumentError, RewardProbabilityPhase,
};
use fsl_replay_base::test_support::fixture_rational;
use fsl_replay_certificate_check::probability_certificate::{
    ExactGraphLimits, ProbabilityBounds, ProbabilityCheck,
};
use ix_trace_rs::trace;

const EXACT: &str = "probabilistic Likely using inf on M over (m: M::Msg) under every scheduler on origin { probability >= 0.95 [ eventually holds(m.delivered) ] }\n";

const FAIR: &str = "probabilistic Likely using ev on M over (m: M::Msg) under every scheduler fair weak Msg::send_a fair strong each Msg::send_b on origin { probability >= 0.95 [ eventually[0,2] holds(m.delivered) ] }\n";

fn accepted(check: &Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError>) -> bool {
    matches!(check, Ok(ExactProbabilityCertificateCheck::Accepted(_)))
}

fn stopped_as(
    check: &Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError>,
    cause: CancelCause,
) -> bool {
    use fsl_foundation::stop_record::StopCause;
    let expected = match cause {
        CancelCause::Deadline => StopCause::Deadline,
        CancelCause::Requested => StopCause::Cancelled,
    };
    matches!(check, Err(ProbabilityDocumentError::Cancelled(actual)) if *actual == cause)
        || matches!(check, Err(ProbabilityDocumentError::Stopped(record)) if record.cause == expected)
}

pub(crate) fn route_item(claim: fsl_replay::ClaimRef<'_>) -> ObligationIdentity {
    claim_identity(claim).expect("the claim's identity")
}

fn wrong_ordinal(item: &ObligationIdentity) -> ObligationIdentity {
    ObligationIdentity::new(item.node().clone(), None, item.ordinal() + 1)
}

/// The minimum is 1-(1/5)^2 = 24/25. Both routes must rebuild the
/// horizon-bearing monitor; consistently changing every occurrence of a
/// pending horizon still describes a different product, not a new proof.
#[trace("FR-1051-AC-25", "FR-201-AC-13", "FR-201-AC-14", "FR-940-AC-58")]
#[test]
fn bounded_monitor_keys_are_rederived_on_source_and_package_routes() {
    use crate::probability_forgery_support::{change_every_key, proof, rational};
    use serde_json::{json, Value};

    fn change_distance(value: &mut Value, changed: &std::cell::Cell<usize>) {
        match value {
            Value::Array(items) if items.first() == Some(&json!("bounded")) => {
                let remaining = items[1][1].as_str().unwrap().parse::<u64>().unwrap();
                items[1][1] = json!((remaining + 1).to_string());
                items[2][0][2][0][3] = json!((remaining + 1).to_string());
                changed.set(changed.get() + 1);
            }
            Value::Array(items) => items
                .iter_mut()
                .for_each(|item| change_distance(item, changed)),
            _ => {}
        }
    }

    let world = World::new(&prob_world::link(
        "probabilistic Bounded using ev on M over (m: M::Msg) under every scheduler on origin { probability >= 0.95 [ eventually[0,2] holds(m.delivered) ] }\n",
    ));
    let document = proof(&world, "Bounded");
    assert!(document["values"]
        .as_array()
        .unwrap()
        .iter()
        .any(|row| row["value"] == rational(24, 25)));
    let mut changed = document.clone();
    let changed_keys = std::cell::Cell::new(0);
    change_every_key(&mut changed, &|key| {
        change_distance(&mut key[5], &changed_keys)
    });
    for row in changed["ranking"].as_array_mut().unwrap() {
        let rank = row["rank"].as_u64().unwrap();
        if rank > 0 {
            row["rank"] = json!(rank + 1);
        }
    }
    assert!(
        changed_keys.get() > 0,
        "the test changes real pending monitor keys"
    );
    let bytes = serde_json::to_vec(&document).unwrap();
    let changed = serde_json::to_vec(&changed).unwrap();
    let mut routes = Vec::new();
    world.on_both_routes(|route, subject, claims, facts| {
        routes.push(route.to_owned());
        let claim = claims
            .iter()
            .zip(facts)
            .find(|(claim, _)| claim.name() == "Bounded")
            .map(|(claim, facts)| fsl_replay::ClaimRef::new(claim, facts))
            .expect("both routes carry the bounded claim");
        let item = route_item(claim);
        let root = TestRoot::new();
        let checked =
            subject.check_document(claims, &item, &bytes, limits(), root.bounds().cancel());
        assert!(accepted(&checked), "{route}: {checked:?}");
        let ExactProbabilityCertificateCheck::Accepted(accepted) = checked.unwrap() else {
            unreachable!()
        };
        assert_eq!(accepted.value(), &fixture_rational(24, 25), "{route}");
        assert!(
            matches!(
                subject.check_document(claims, &item, &changed, limits(), root.bounds().cancel()),
                Ok(ExactProbabilityCertificateCheck::Rejected(
                    fsl_replay::ProbabilityCertificateRejection {
                        rule: fsl_replay::ProbabilityCertificateRule::Malformed,
                        at: fsl_replay::ProbabilityCertificateLocus::Member("values"),
                    },
                ))
            ),
            "{route}: changing every key cannot change the checked horizon",
        );
    });
    assert_eq!(routes, ["source", "package"]);
}

/// A named population in the atom needs the same admitted catalog as the
/// operation postcondition used by the deletion witness below.
#[trace("FR-391-AC-7", "FR-940-AC-39", "FR-940-AC-58")]
#[test]
fn bounded_population_predicate_reads_the_admitted_catalog_on_both_routes() {
    let world = World::new(&prob_world::coin(
        "probabilistic Present using ev on M over (c: M::Coin) under Even on origin { probability >= 0.5 [ eventually[0,0] holds(count(o in M::coins where true) = 1 and c.v = 0) ] }",
    ));
    let document = crate::probability_forgery_support::proof(&world, "Present");
    let bytes = serde_json::to_vec(&document).unwrap();
    let mut routes = Vec::new();
    world.on_both_routes(|route, subject, claims, facts| {
        routes.push(route.to_owned());
        let claim = claims
            .iter()
            .zip(facts)
            .find(|(claim, _)| claim.name() == "Present")
            .map(|(claim, facts)| fsl_replay::ClaimRef::new(claim, facts))
            .expect("both routes project the population predicate");
        let root = TestRoot::new();
        let checked = subject.check_document(
            claims,
            &route_item(claim),
            &bytes,
            limits(),
            root.bounds().cancel(),
        );
        let Ok(ExactProbabilityCertificateCheck::Accepted(token)) = checked else {
            panic!("{route}: the one initial coin satisfies the atom: {checked:?}");
        };
        assert_eq!(token.value(), &fixture_rational(1, 1), "{route}");
    });
    assert_eq!(routes, ["source", "package"]);
}

#[trace("TC-641", "FR-196-AC-5", "FR-202-AC-5", "FR-940-AC-39", "FR-940-AC-58")]
#[test]
fn bounded_undefined_observation_replays_on_source_and_package_routes() {
    use fsl_replay::ProbabilityWitnessReplay;
    let world = World::new(&prob_world::coin(
        "probabilistic Undefined using ev on M over (c: M::Coin) under Even on origin { probability >= 0.5 [ always[0,3] holds(c.v = 0) ] }",
    ));
    let mut witness = crate::exact_probabilistic_item::undefined_evidence(&world, "Undefined");
    assert_eq!(witness.evaluation.site.position, 1);
    assert_eq!(witness.path.paths[0].steps.len(), 1);
    let limits = world
        .request("Undefined", fsl_replay::ModelCheckLimits::default())
        .limits;
    let mut routes = Vec::new();
    world.on_both_routes(|route, subject, claims, facts| {
        routes.push(route.to_owned());
        let claim = claims
            .iter()
            .zip(facts)
            .find(|(claim, _)| claim.name() == "Undefined")
            .map(|(claim, facts)| fsl_replay::ClaimRef::new(claim, facts))
            .expect("the package projection retains the bounded G claim");
        let item = route_item(claim);
        assert_eq!(
            item, witness.path.item,
            "{route}: occurrence identity survives projection"
        );
        let root = TestRoot::new();
        let replay = subject.replay_undefined(&item, &witness, &limits, root.bounds().cancel());
        let Ok(ProbabilityWitnessReplay::Reproduced(token)) = replay else {
            panic!("{route}: the hand-derived deletion path must replay: {replay:?}");
        };
        assert_eq!(token.mass(), Some(&fixture_rational(1, 2)), "{route}");
        assert_eq!(
            token.undefined().unwrap().product_state,
            witness.product_state,
            "{route}: first undefined read does not advance the monitor"
        );
        let mut stopped = limits;
        stopped.model.max_automaton_states = 0;
        assert!(
            matches!(
                subject.replay_undefined(&item, &witness, &stopped, root.bounds().cancel()),
                Err(fsl_replay::ProbabilityWitnessError::Limit {
                    limit: fsl_replay::ModelCheckLimit::ExactProbMaxAutomatonStates,
                    value: 0,
                })
            ),
            "{route}: the monitor's reserved initial state needs admission"
        );
        let original_position = std::mem::replace(&mut witness.evaluation.site.position, 0);
        assert!(
            matches!(
                subject.replay_undefined(&item, &witness, &limits, root.bounds().cancel()),
                Ok(ProbabilityWitnessReplay::Parity)
            ),
            "{route}"
        );
        witness.evaluation.site.position = original_position;
    });
    assert_eq!(routes, ["source", "package"]);
}

#[trace("FR-1051-AC-24")]
#[test]
fn the_document_entries_accept_the_claims_own_certificate_and_refuse_a_wrong_ordinal() {
    let world = World::new(&prob_world::link(EXACT));
    let twin = World::new(&prob_world::link(EXACT));
    let foreign = twin.package.checked().probabilistic_model().claims();
    let bytes = produce(&world, "Likely");
    let name = "Likely";
    world.on_both_routes(|route, subject, claims, _facts| {
        let item = route_item(world.claim(name));
        let item = &item;
        let root = TestRoot::new();
        let bounds = ProbabilityBounds::new(&limits(), root.bounds().cancel());
        let check = ProbabilityCheck::start(&bounds);
        assert!(
            accepted(&subject.check_document(
                claims,
                item,
                &bytes,
                limits(),
                root.bounds().cancel()
            )),
            "{route}: check_document accepts the claim's own certificate"
        );
        assert!(
            accepted(&subject.check_document_as(
                claims,
                item,
                &bytes,
                CertificateRole::Claim,
                limits(),
                root.bounds().cancel()
            )),
            "{route}: check_document_as accepts it as a claim certificate"
        );
        let wrong = wrong_ordinal(item);
        assert!(
            matches!(
                subject.check_document(claims, &wrong, &bytes, limits(), root.bounds().cancel()),
                Err(ProbabilityDocumentError::IdentityMismatch)
            ),
            "{route}: a wrong ordinal is an identity mismatch"
        );
        assert!(
            matches!(
                subject.check_document(foreign, item, &bytes, limits(), root.bounds().cancel()),
                Err(ProbabilityDocumentError::IdentityMismatch)
            ),
            "{route}: an equal claim list checked separately is another list"
        );
        assert!(
            matches!(
                subject.check_document_as(
                    foreign,
                    item,
                    &bytes,
                    CertificateRole::Claim,
                    limits(),
                    root.bounds().cancel()
                ),
                Err(ProbabilityDocumentError::IdentityMismatch)
            ),
            "{route}: check_document_as refuses another list"
        );
        assert!(
            subject
                .instancing(claims, item, root.bounds().cancel(), &check)
                .is_ok(),
            "{route}: the subject's own list binds for instancing"
        );
        assert!(
            matches!(
                subject.instancing(foreign, item, root.bounds().cancel(), &check),
                Err(ProbabilityDocumentError::IdentityMismatch)
            ),
            "{route}: instancing refuses another list"
        );
        assert!(
            matches!(
                subject.check_timed_chain_refutation(
                    foreign,
                    item,
                    &bytes,
                    limits(),
                    root.bounds().cancel(),
                    None
                ),
                Err(ProbabilityDocumentError::IdentityMismatch)
            ),
            "{route}: the chain check refuses another list"
        );
        assert!(
            matches!(
                subject.reproduce_timed_chain_refutation(
                    foreign,
                    item,
                    &bytes,
                    limits(),
                    root.bounds().cancel(),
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
    let foreign = twin.package.checked().probabilistic_model().claims();
    let bytes = produce(&world, "Lower");
    let name = "Lower";
    world.on_both_routes(|route, subject, claims, _facts| {
        let item = route_item(world.claim(name));
        let item = &item;
        let root = TestRoot::new();
        assert!(
            matches!(
                subject.check_long_run_observing(
                    foreign,
                    item,
                    &bytes,
                    limits(),
                    root.bounds().cancel(),
                    &mut PhaseProbe::watching(),
                ),
                Err(ProbabilityDocumentError::IdentityMismatch)
            ),
            "{route}: the long-run entry refuses another list"
        );
        assert!(
            matches!(
                subject.check_long_run_with_identity(
                    foreign,
                    item,
                    &bytes,
                    limits(),
                    IdentityLimits::default(),
                    root.bounds().cancel(),
                ),
                Err(ProbabilityDocumentError::IdentityMismatch)
            ),
            "{route}: the identity-limited long-run entry refuses another list"
        );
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
                root.bounds().cancel(),
                &mut watch,
            );
            assert!(accepted(&control), "{route}: {phase:?}");
            assert!(watch.has_reached(phase), "{route}: reached {phase:?}");
            for cause in [CancelCause::Requested, CancelCause::Deadline] {
                let mut stop = PhaseProbe::stopping_at(phase, cause);
                let stopping_root = TestRoot::new();
                let stopped = subject.check_long_run_observing(
                    claims,
                    item,
                    &bytes,
                    limits(),
                    stopping_root.bounds().cancel(),
                    &mut stop,
                );
                assert!(stopped_as(&stopped, cause), "{route}: stop at {phase:?}");
            }
        }
        let error = subject
            .check_long_run_with_identity(
                claims,
                item,
                &bytes,
                limits(),
                IdentityLimits { input_bytes: 0 },
                root.bounds().cancel(),
            )
            .unwrap_err();
        let ProbabilityDocumentError::KeyEncoding(
            fsl_foundation::diagnostic::EncodingRefusal::Limit(exceeded),
        ) = error
        else {
            panic!("{route}: expected the identity-input refusal, got {error:?}")
        };
        assert_eq!(exceeded.setting(), Setting::IdentityInputBytes);
        assert_eq!(exceeded.configured_bound(), 0);
    });
}

#[trace("FR-1051-AC-24", "FR-201-AC-47", "FR-940-AC-58")]
#[test]
fn the_bounded_fair_entry_observes_each_stage_and_stops_at_it() {
    let world = World::new(&prob_world::link(FAIR));
    let twin = World::new(&prob_world::link(FAIR));
    let foreign = twin.package.checked().probabilistic_model().claims();
    let bytes = produce(&world, "Likely");
    let name = "Likely";
    world.on_both_routes(|route, subject, claims, _facts| {
        let item = route_item(world.claim(name));
        let item = &item;
        let root = TestRoot::new();
        assert!(
            matches!(
                subject.check_bounded_fair_observing(
                    foreign,
                    item,
                    &bytes,
                    limits(),
                    root.bounds().cancel(),
                    &mut PhaseProbe::watching(),
                ),
                Err(ProbabilityDocumentError::IdentityMismatch)
            ),
            "{route}: the bounded-fair entry refuses another list"
        );
        assert!(
            claims.iter().any(|claim| claim.name() == name),
            "{route}: the bounded-fair claim is projected"
        );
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
                root.bounds().cancel(),
                &mut watch,
            );
            assert!(accepted(&control), "{route}: {phase:?}");
            assert!(watch.has_reached(phase), "{route}: reached {phase:?}");
            let mut stop = PhaseProbe::stopping_at(phase, CancelCause::Requested);
            let stopping_root = TestRoot::new();
            assert!(
                stopped_as(
                    &subject.check_bounded_fair_observing(
                        claims,
                        item,
                        &bytes,
                        limits(),
                        stopping_root.bounds().cancel(),
                        &mut stop
                    ),
                    CancelCause::Requested,
                ),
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
    let foreign = twin.package.checked().probabilistic_model().claims();
    let bytes = produce(&world, "Likely");
    let name = "Likely";
    world.on_both_routes(|route, subject, claims, _facts| {
        let item = route_item(world.claim(name));
        let item = &item;
        let root = TestRoot::new();
        assert!(
            matches!(
                subject.check_cyclic_mdp_observing(
                    foreign,
                    item,
                    &bytes,
                    limits(),
                    root.bounds().cancel(),
                    &mut PhaseProbe::watching(),
                ),
                Err(ProbabilityDocumentError::IdentityMismatch)
            ),
            "{route}: the cyclic MDP entry refuses another list"
        );
        assert!(
            matches!(
                subject.check_cyclic_mdp_with_identity(
                    foreign,
                    item,
                    &bytes,
                    limits(),
                    root.bounds().cancel(),
                    IdentityLimits::default(),
                ),
                Err(ProbabilityDocumentError::IdentityMismatch)
            ),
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
                root.bounds().cancel(),
                &mut watch,
            );
            assert!(accepted(&control), "{route}: {phase:?}");
            assert!(watch.has_reached(phase), "{route}: reached {phase:?}");
            let mut stop = PhaseProbe::stopping_at(phase, CancelCause::Deadline);
            let stopping_root = TestRoot::new();
            assert!(
                stopped_as(
                    &subject.check_cyclic_mdp_observing(
                        claims,
                        item,
                        &bytes,
                        limits(),
                        stopping_root.bounds().cancel(),
                        &mut stop
                    ),
                    CancelCause::Deadline,
                ),
                "{route}: stop at {phase:?}"
            );
        }
        let error = subject
            .check_cyclic_mdp_with_identity(
                claims,
                item,
                &bytes,
                limits(),
                root.bounds().cancel(),
                IdentityLimits { input_bytes: 0 },
            )
            .unwrap_err();
        assert!(
            matches!(
                error,
                ProbabilityDocumentError::KeyEncoding(
                    fsl_foundation::diagnostic::EncodingRefusal::Limit(_)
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
    let foreign = twin.package.checked().probabilistic_model().claims();
    let bytes = produce(&world, "Cost");
    let name = "Cost";
    world.on_both_routes(|route, subject, claims, _facts| {
        let item = route_item(world.claim(name));
        let item = &item;
        let root = TestRoot::new();
        assert!(
            matches!(
                subject.check_cyclic_reward_observing(
                    foreign,
                    item,
                    &bytes,
                    limits(),
                    root.bounds().cancel(),
                    &mut PhaseProbe::watching(),
                ),
                Err(ProbabilityDocumentError::IdentityMismatch)
            ),
            "{route}: the cyclic reward entry refuses another list"
        );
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
                root.bounds().cancel(),
                &mut watch,
            );
            assert!(accepted(&control), "{route}: {phase:?}");
            assert!(watch.has_reached(phase), "{route}: reached {phase:?}");
            let mut stop = PhaseProbe::stopping_at(phase, CancelCause::Requested);
            let stopping_root = TestRoot::new();
            assert!(
                stopped_as(
                    &subject.check_cyclic_reward_observing(
                        claims,
                        item,
                        &bytes,
                        limits(),
                        stopping_root.bounds().cancel(),
                        &mut stop
                    ),
                    CancelCause::Requested,
                ),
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
    let foreign = twin.package.checked().probabilistic_model().claims();
    let item = {
        let occurrence = world
            .claim("Likely")
            .claim()
            .occurrence()
            .expect("a package identity");
        ObligationIdentity::new(occurrence.node().clone(), None, 0)
    };
    world.on_both_routes(|route, subject, claims, _facts| {
        let root = TestRoot::new();
        let bounds = ProbabilityBounds::new(&limits(), root.bounds().cancel());
        let check = ProbabilityCheck::start(&bounds);
        assert!(
            matches!(
                subject.check_exact_reachability(
                    claims,
                    &item,
                    &ExactProbabilityCertificate { values: Vec::new() },
                    ExactGraphLimits {
                        max_states: 1_000,
                        max_edges: 1_000
                    },
                    root.bounds().cancel(),
                    &check,
                ),
                Ok(ExactProbabilityCertificateCheck::NoInstance)
            ),
            "{route}: an empty over-population is no instance"
        );
        assert!(
            matches!(
                subject.check_exact_reachability(
                    foreign,
                    &item,
                    &ExactProbabilityCertificate { values: Vec::new() },
                    ExactGraphLimits {
                        max_states: 1_000,
                        max_edges: 1_000
                    },
                    root.bounds().cancel(),
                    &check,
                ),
                Err(ExactProbabilityGraphError::ClaimNotBound)
            ),
            "{route}: an equal claim list checked separately is another list"
        );
    });
}
