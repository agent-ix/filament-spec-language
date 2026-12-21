// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051 tests of the checker subject's replay methods (QSL-3501): a
//! refutation's negative witness and an undefined path replay through
//! `ProbabilityCheckSubject` on both routes, and a witness that does not
//! belong to the item stays a mismatch. Expected values are the fixtures' own
//! (a horizon-zero cylinder of mass 1; an undefined read at position 1).
use super::{ratio, settle};
use crate::prob_world::{self, World};
use filament_exact::Cancel;
use fsl_replay::{
    ModelCheckLimits, PhaseProbe, ProbabilityDocumentError, ProbabilityWitnessReplay, TerminalValue,
};
use fsl_replay_base::test_support::FixtureCheckedCopy;
use ix_trace_rs::trace;

#[trace("FR-1051-AC-24", "FR-203-AC-32", "FR-940-AC-58")]
#[test]
fn a_refutation_witness_replays_through_the_subject_on_both_routes() {
    let claims = "probabilistic True using ev on M over (c: M::Coin) under Even on origin { probability >= 0.5 [ always[0,0] holds(c.v = 0) ] }\n\
        probabilistic False using ev on M over (c: M::Coin) under Even on origin { probability >= 0.5 [ always[0,0] holds(c.v = 1) ] }";
    let mut model = prob_world::coin(claims);
    model
        .body
        .push_str("\npre Never using v on M::Coin::drop { false }\n");
    let world = World::new(&model);
    let twin = World::new(&model);
    let foreign = twin.package.checked().probabilistic_model().claims();
    let refuted = settle(&world, "False", ModelCheckLimits::default());
    assert!(matches!(
        refuted
            .terminal()
            .expect("the false claim settles")
            .value()
            .native_value(),
        TerminalValue::Refuted
    ));
    let witness = refuted
        .probabilistic_counterexample
        .as_ref()
        .expect("reproduced evidence")
        .evidence();
    let limits = world.request("False", ModelCheckLimits::default()).limits;
    world.on_both_routes(|route, subject, claims, _facts| {
        let foreign_item = crate::probability_subject_api::route_item(world.claim("False"));
        let mut foreign_witness = crate::state_probabilistic_replay::copy_witness(&world, witness);
        foreign_witness.item = foreign_item.clone();
        let on_each_limits =
            fsl_replay::ProbabilityDocumentLimits::for_exact(&limits);
        assert!(
            matches!(
                subject
                    .replay_on_each_witness(
                        foreign,
                        &foreign_item,
                        &foreign_witness,
                        on_each_limits,
                        8,
                        &Cancel::new(),
                    )
                    .map(|_| ()),
                Err(ProbabilityDocumentError::IdentityMismatch)
            ),
            "{route}: the on-each replay refuses another list"
        );
        assert!(
            matches!(
                subject
                    .replay_on_each_witness_with_work_scope(
                        foreign,
                        &foreign_item,
                        &foreign_witness,
                        on_each_limits,
                        8,
                        &Cancel::new(),
                        None,
                    )
                    .map(|_| ()),
                Err(ProbabilityDocumentError::IdentityMismatch)
            ),
            "{route}: the work-scoped on-each replay refuses another list"
        );
        assert!(
            claims.iter().any(|claim| claim.name() == "False"),
            "{route}: the horizon-zero claim is projected"
        );
        let item = crate::probability_subject_api::route_item(world.claim("False"));
        let mut routed = crate::state_probabilistic_replay::copy_witness(&world, witness);
        routed.item = item.clone();
        let witness = &routed;
        let item = &item;
        let mass = |replay: Result<ProbabilityWitnessReplay, _>| match replay {
            Ok(ProbabilityWitnessReplay::Reproduced(token)) => {
                token.mass().expect("replayed path-set mass").fixture_copy()
            }
            other => panic!("{route}: the horizon-zero refutation reproduces: {other:?}"),
        };
        assert_eq!(
            mass(subject.replay_witness(&witness.item, witness, &limits, &Cancel::new())),
            ratio(1, 1),
            "{route}: replay_witness"
        );
        assert_eq!(
            mass(subject.replay_witness_with_work_scope(
                &witness.item,
                witness,
                &limits,
                &Cancel::new(),
                None
            )),
            ratio(1, 1),
            "{route}: replay_witness_with_work_scope"
        );
        let mut watch = PhaseProbe::watching();
        assert_eq!(
            mass(subject.replay_witness_observing(
                &witness.item,
                witness,
                &limits,
                &Cancel::new(),
                &mut watch
            )),
            ratio(1, 1),
            "{route}: replay_witness_observing"
        );
        // A refutation of an `on origin` claim is not an `on each` witness.
        assert!(
            matches!(
                subject
                    .replay_on_each_witness(
                        claims,
                        item,
                        witness,
                        fsl_replay::ProbabilityDocumentLimits::for_exact(
                            &limits,
                        ),
                        8,
                        &Cancel::new(),
                    )
                    .map(|_| ()),
                Err(ProbabilityDocumentError::Unsupported)
            ),
            "{route}: replay_on_each_witness on an `on origin` claim"
        );
        assert!(
            matches!(
                subject
                    .replay_on_each_witness_with_work_scope(
                        claims,
                        item,
                        witness,
                        fsl_replay::ProbabilityDocumentLimits::for_exact(
                            &limits,
                        ),
                        8,
                        &Cancel::new(),
                        None,
                    )
                    .map(|_| ()),
                Err(ProbabilityDocumentError::Unsupported)
            ),
            "{route}: the work-scoped on-each replay"
        );
    });
}

#[trace("FR-1051-AC-24", "FR-203-AC-33", "FR-940-AC-58")]
#[test]
fn an_undefined_path_replays_through_the_subject_on_both_routes() {
    let claims = "probabilistic Open using ev on M over (c: M::Coin) under Even on origin \
        { probability >= 0.5 [ always[0,3] holds(c.v = 0) ] }\n\
        probabilistic Decided using ev on M over (c: M::Coin) under Even on origin \
        { probability >= 0.5 [ always[0,3] holds(c.v = 1) ] }";
    let world = World::new(&prob_world::coin(claims));
    let witness = super::undefined_evidence(&world, "Open");
    let limits = world.request("Open", ModelCheckLimits::default()).limits;
    world.on_both_routes(|route, subject, claims, _facts| {
        assert!(
            claims.iter().any(|claim| claim.name() == "Open"),
            "{route}: the bounded claim is projected"
        );
        let mut routed = super::copy_undefined_witness(&world, &witness);
        routed.path.item = crate::probability_subject_api::route_item(world.claim("Open"));
        let witness = routed;
        for replay in [
            subject.replay_undefined(&witness.path.item, &witness, &limits, &Cancel::new()),
            subject.replay_undefined_with_work_scope(
                &witness.path.item,
                &witness,
                &limits,
                &Cancel::new(),
                None,
            ),
        ] {
            assert!(
                matches!(replay, Ok(ProbabilityWitnessReplay::Reproduced(_))),
                "{route}: the undefined path reproduces: {replay:?}"
            );
        }
        let mut forged = super::copy_undefined_witness(&world, &witness);
        forged.evaluation.site.position = 0;
        assert!(
            matches!(
                subject.replay_undefined(&forged.path.item, &forged, &limits, &Cancel::new()),
                Ok(ProbabilityWitnessReplay::Parity)
            ),
            "{route}: a forged read position is a parity mismatch"
        );
        let other = crate::probability_subject_api::route_item(world.claim("Decided"));
        assert!(
            matches!(
                subject.replay_undefined(&other, &witness, &limits, &Cancel::new()),
                Err(fsl_replay::ProbabilityWitnessError::Refused)
            ),
            "{route}: a witness named for another item is refused"
        );
    });
}

#[trace("FR-1051-AC-24", "FR-203-AC-8")]
#[test]
fn an_exact_eventuality_refutation_replays_through_the_subject_on_both_routes() {
    let claim = "probabilistic TooLikely using inf on M over (m: M::Msg) under Even on origin \
         { probability >= rational(99, 100) [ eventually holds(m.delivered) ] }";
    let world = World::new(&prob_world::link(claim));
    let refuted = settle(&world, "TooLikely", ModelCheckLimits::default());
    assert!(matches!(
        refuted
            .terminal()
            .expect("the claim settles")
            .value()
            .native_value(),
        TerminalValue::Refuted
    ));
    let found = refuted
        .probabilistic_counterexample
        .as_ref()
        .expect("reproduced evidence");
    let witness = found.evidence();
    assert!(!witness.paths.is_empty());
    let limits = world
        .request("TooLikely", ModelCheckLimits::default())
        .limits;
    world.on_both_routes(|route, subject, claims, _facts| {
        assert!(
            claims.iter().any(|claim| claim.name() == "TooLikely"),
            "{route}: the package route reads an exact eventuality claim"
        );
        let Ok(ProbabilityWitnessReplay::Reproduced(token)) =
            subject.replay_witness(&witness.item, witness, &limits, &Cancel::new())
        else {
            panic!("{route}: the refutation reproduces");
        };
        // The exact probability is 391/400 (the claim's own fixture), under
        // 99/100.
        assert_eq!(
            token.mass().expect("replayed path-set mass"),
            found.mass().expect("replayed path-set mass"),
            "{route}"
        );
        let mut other = crate::state_probabilistic_replay::copy_witness(&world, witness);
        other.item = fsl_package::ObligationIdentity::new(
            witness.item.node().clone(),
            None,
            witness.item.ordinal() + 1,
        );
        assert!(
            matches!(
                subject.replay_witness(&other.item, &other, &limits, &Cancel::new()),
                Err(fsl_replay::ProbabilityWitnessError::Refused)
                    | Err(fsl_replay::ProbabilityWitnessError::Graph(_))
            ),
            "{route}: a wrong ordinal does not bind"
        );
    });
}
