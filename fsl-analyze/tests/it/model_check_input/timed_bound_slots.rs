// SPDX-License-Identifier: AGPL-3.0-or-later
//! A bounded family retains the selected held slot and its original data.

use super::*;
use filament_exact::{Integer, Rational};
use fsl_eval::simulation::model::{ClockValuation, TimedState, TimedSystem};
use serde_json::json;

fn third_clock(timed: &TimedSystem<'_, '_>) -> TimedState {
    let initial = timed.initial().expect("the original initial domain");
    let [initial] = initial.as_slice() else {
        panic!("one genuine initial state");
    };
    let mut values = initial.clocks().values().to_vec();
    let mut slots = Vec::new();
    for (index, place) in timed.places().iter().enumerate() {
        assert!(timed.live(place, initial.discrete()));
        let [slot] = place.slots() else {
            panic!("one original collection selector");
        };
        slots.push(*slot);
        values[index] =
            Rational::from_integer(Integer::from(if *slot == 2 { 2_i64 } else { 0_i64 }));
    }
    assert_eq!(slots, [0, 1, 2]);
    TimedState::new(initial.discrete().clone(), ClockValuation::new(values))
}

#[trace("FR-940-AC-79")]
#[test]
#[ignore = "QSL-4471: bounded family producer writes names strict admission refuses; closeout"]
fn admitted_bounded_family_keeps_held_two_and_its_element_data() {
    for body in ["e.x >= 1 ms", "e.n = 2 and e.x >= 1 ms"] {
        let timer = |number: &str| {
            json!({"record": {
                "type": crate::timed_world::ident("Timer"),
                "fields": {"n": {"integer": number}}
            }})
        };
        let world = crate::timed_world::world_holding(
            &crate::timed_world::timers_document(3, &[("send", &[])]),
            "",
            &format!(
                "{DIRECT_DENSE}pre Selected using v on M::Call::send {{ exists(e in self.ts: {body}) }}\n"
            ),
            &json!({"ts": {"sequence": [timer("0"), timer("1"), timer("2")]}}),
        );
        let source_system = world.system();
        let source = TimedSystem::new(&source_system, "M").expect("source timed model");
        let source_state = third_clock(&source);
        let source_steps = source
            .steps(&source_state)
            .expect("the original bounded guard evaluates");
        assert_eq!(source_steps.len(), 1, "only Held(2) satisfies {body}");
        let expected = source
            .state_key(&source_steps[0].1)
            .expect("original successor key");

        let handoff = timed_forms::admitted(&world);
        let bare = bare(&handoff);
        let timed_rows = fsl_package::TimedModelNodes::from_admitted(bare.package())
            .expect("the strictly admitted timed rows");
        let binder_facts = timed_rows
            .iter()
            .flat_map(|root| &root.guards)
            .flat_map(|guard| &guard.parts)
            .flat_map(|part| &part.binders)
            .filter_map(|id| {
                bare.package()
                    .resolved_graph()
                    .nodes
                    .iter()
                    .find(|node| node.node_id == *id)
                    .map(|node| &node.body)
            })
            .collect::<Vec<_>>();
        let owner = PackageModelInput::of(
            &bare,
            world.request().packages,
            ModelNormalizationLimits::default(),
        )
        .unwrap_or_else(|error| {
            panic!(
                "strict package preserves bounded held-slot inputs: {error:?}; admitted binders: {binder_facts:?}"
            )
        });
        let mut request = world.request();
        request.input = owner.input();
        let package_system = ModelSystem::new(request).expect("the same admitted model");
        let package = TimedSystem::new(&package_system, "test/timed").expect("package timed model");
        let package_state = third_clock(&package);
        assert_eq!(source.places().len(), package.places().len());
        for index in 0..source.places().len() {
            assert_eq!(
                source.clock_place_identity(index),
                package.clock_place_identity(index)
            );
        }
        assert_eq!(source_state.clocks(), package_state.clocks());
        let steps = package
            .steps(&package_state)
            .expect("the same bounded guard evaluates");
        assert_eq!(steps.len(), 1, "the package keeps Held(2): {body}");
        assert_eq!(
            package.state_key(&steps[0].1).expect("package successor"),
            expected
        );
    }
}

/// Strict-admission adverse control for the bounded producer prerequisite.
/// The closeout removes this control when it restores the positive above.
#[trace("FR-940-AC-6")]
#[test]
fn bounded_family_producer_emits_a_package_that_strict_admission_refuses() {
    for body in ["e.x >= 1 ms", "e.n = 2 and e.x >= 1 ms"] {
        let timer = |number: &str| {
            json!({"record": {
                "type": crate::timed_world::ident("Timer"),
                "fields": {"n": {"integer": number}}
            }})
        };
        let world = crate::timed_world::world_holding(
            &crate::timed_world::timers_document(3, &[("send", &[])]),
            "",
            &format!(
                "{DIRECT_DENSE}pre Selected using v on M::Call::send {{ exists(e in self.ts: {body}) }}\n"
            ),
            &json!({"ts": {"sequence": [timer("0"), timer("1"), timer("2")]}}),
        );
        let emission = fsl_package::emit(
            &world.package,
            &fsl_package::EmitRequest::new(EmitLimits::fixture()).through_original_operation(),
        )
        .expect("the same genuine source emits");
        let Err(refusal) = fsl_package::admit_checked_package(
            emission.package().bytes(),
            world.request().packages,
            V2ReadLimits::fixture(),
        ) else {
            panic!("bounded producer prerequisite changed; restore its positive control");
        };
        assert_eq!(
            refusal.code,
            fsl_foundation::diagnostic::Code::InvalidPackage
        );
    }
}
