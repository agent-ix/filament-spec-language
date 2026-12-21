// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admitted universal clock bounds retain live-slot semantics and identities.

use super::*;
use fsl_eval::simulation::model::TimedSystem;
use fsl_replay_base::test_support::fixture_rational;
use serde_json::json;

#[trace("FR-940-AC-6", "FR-230-AC-56")]
#[test]
fn admitted_quantified_time_invariant_bounds_live_slots_and_is_vacuous_when_empty() {
    let timer = |number: &str| {
        json!({"record": {
            "type": crate::timed_world::ident("Timer"),
            "fields": {"n": {"integer": number}}
        }})
    };
    for elements in [Vec::new(), vec![timer("0"), timer("1")]] {
        let live_count = elements.len();
        let world = crate::timed_world::world_holding(
            &crate::timed_world::timers_document(3, &[]),
            "",
            &format!(
                "{DIRECT_DENSE}time invariant All when {{ true }} {{ forall(e in self.ts: e.x <= 9 ms) }}\n"
            ),
            &json!({"ts": {"sequence": elements}}),
        );
        let handoff = timed_forms::admitted(&world);
        let bare = bare(&handoff);
        let root = crate::route::TestRoot::new();
        let mut exec = root.exec();
        let mut budget = fsl_package::V2ReadLimits::fixture()
            .native_join_budget()
            .with_execution(exec.bounds(), exec.builder());
        let input = PackageModelInput::of(
            &bare,
            world.request().packages,
            ModelNormalizationLimits::default(),
            &mut budget,
        )
        .expect("admitted universal invariant input");
        let mut request = world.request();
        request.input = input.input();
        let package_system = ModelSystem::new(request, &mut exec).expect("package model system");
        let source_system =
            ModelSystem::new(world.request(), &mut exec).expect("source model system");
        let source = TimedSystem::new(&source_system, "M", &exec).expect("source timed model");
        let package =
            TimedSystem::new(&package_system, "test/timed", &exec).expect("package timed model");
        assert_eq!(
            source.places().len(),
            3,
            "three original bounded slot places"
        );
        assert_eq!(package.places().len(), source.places().len());
        for index in 0..source.places().len() {
            let original = source
                .clock_place_identity(index)
                .expect("original source clock-place identity");
            assert_eq!(
                package.clock_place_identity(index).as_ref(),
                Some(&original),
                "the admitted invariant retains the original place identity"
            );
        }
        let source_initial = source.initial(&exec).expect("source initial clocks");
        let package_initial = package.initial(&exec).expect("package initial clocks");
        assert_eq!(source_initial.len(), 1);
        assert_eq!(package_initial.len(), 1);
        assert_eq!(
            source_initial[0].clocks().values(),
            package_initial[0].clocks().values(),
            "initial clock valuations retain their original order"
        );
        for (timed, initial) in [
            (&source, &source_initial[0]),
            (&package, &package_initial[0]),
        ] {
            assert_eq!(
                timed
                    .places()
                    .iter()
                    .filter(|place| timed
                        .live(place, initial.discrete(), &exec)
                        .expect("live-place query"))
                    .count(),
                live_count,
                "only the snapshot's actual elements have live clocks"
            );
        }
        for delay in [9_i64, 10] {
            let duration = fixture_rational(delay, 1);
            let source_delayed = source
                .delay(&source_initial[0], &duration, &mut exec)
                .expect("source invariant delay check");
            let package_delayed = package
                .delay(&package_initial[0], &duration, &mut exec)
                .expect("admitted invariant delay check");
            let allowed = live_count == 0 || delay == 9;
            assert_eq!(
                source_delayed.is_some(),
                allowed,
                "source: {live_count} live slots at {delay} ms"
            );
            assert_eq!(
                package_delayed.is_some(),
                allowed,
                "package: {live_count} live slots at {delay} ms"
            );
            if let (Some(source_state), Some(package_state)) = (source_delayed, package_delayed) {
                assert_eq!(
                    source_state.clocks().values(),
                    package_state.clocks().values(),
                    "accepted delays preserve exact original clock valuations"
                );
                for (index, place) in source.places().iter().enumerate() {
                    if source
                        .live(place, source_state.discrete(), &exec)
                        .expect("live-place query")
                    {
                        assert_eq!(
                            source_state.clocks().values()[index],
                            duration,
                            "every live slot reaches the exact accepted delay"
                        );
                    }
                }
            }
        }
    }
}
