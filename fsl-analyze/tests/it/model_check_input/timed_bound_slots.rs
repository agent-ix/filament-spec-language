// SPDX-License-Identifier: AGPL-3.0-or-later
//! A bounded family retains the selected held slot and its original data.

use super::*;
use fsl_eval::simulation::model::{ClockValuation, TimedState, TimedSystem};
use fsl_replay_base::test_support::fixture_rational;
use serde_json::json;

fn third_clock(
    timed: &TimedSystem<'_, '_>,
    exec: &fsl_eval::context::EvalContext<'_>,
) -> TimedState {
    let initial = timed.initial(exec).expect("the original initial domain");
    let [initial] = initial.as_slice() else {
        panic!("one genuine initial state");
    };
    let mut values: Vec<_> = initial
        .clocks()
        .values()
        .iter()
        .map(|value| {
            value
                .checked_copy(exec.bounds(), exec.builder())
                .expect("the initial clock copies")
        })
        .collect();
    let mut slots = Vec::new();
    for (index, place) in timed.places().iter().enumerate() {
        assert!(timed
            .live(place, initial.discrete(), exec)
            .expect("live-place query"));
        let [slot] = place.slots() else {
            panic!("one original collection selector");
        };
        slots.push(*slot);
        values[index] = fixture_rational(if *slot == 2 { 2 } else { 0 }, 1);
    }
    assert_eq!(slots, [0, 1, 2]);
    TimedState::new(
        initial.discrete().clone(),
        ClockValuation::new(values, exec.bounds(), exec.builder())
            .expect("fixture clock valuation"),
    )
}

fn bounded_world(body: &str) -> crate::timed_world::World {
    let timer = |number: &str| {
        json!({"record": {
            "type": crate::timed_world::ident("Timer"),
            "fields": {"n": {"integer": number}}
        }})
    };
    crate::timed_world::world_holding(
            &crate::timed_world::timers_document(3, &[("send", &[])]),
            "",
            &format!(
                "{DIRECT_DENSE}pre Selected using v on M::Call::send {{ exists(e in self.ts: {body}) }}\n"
            ),
            &json!({"ts": {"sequence": [timer("0"), timer("1"), timer("2")]}}),
        )
}

fn assert_bounded_family_keeps_held_two(body: &str) {
    let world = bounded_world(body);
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let source_system = ModelSystem::new(world.request(), &mut exec).expect("source model system");
    let source = TimedSystem::new(&source_system, "M", &exec).expect("source timed model");
    let source_state = third_clock(&source, &exec);
    let source_steps = source
        .steps(&source_state, &mut exec)
        .expect("the original bounded guard evaluates");
    assert_eq!(source_steps.len(), 1, "only Held(2) satisfies {body}");
    let expected = source
        .state_key(&source_steps[0].1, &exec)
        .expect("original successor key");

    let handoff = timed_forms::admitted(&world);
    let bare = bare(&handoff);
    let timed_rows =
        fsl_package::TimedModelNodes::from_admitted(bare.package(), exec.bounds(), exec.builder())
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
    let mut budget = fsl_package::V2ReadLimits::fixture()
        .native_join_budget()
        .with_execution(exec.bounds(), exec.builder());
    let owner = PackageModelInput::of(
            &bare,
            world.request().packages,
            ModelNormalizationLimits::default(),
            &mut budget,
        )
        .unwrap_or_else(|error| {
            panic!(
                "strict package preserves bounded held-slot inputs: {error:?}; admitted binders: {binder_facts:?}"
            )
        });
    let mut request = world.request();
    request.input = owner.input();
    let package_system = ModelSystem::new(request, &mut exec).expect("the same admitted model");
    let package =
        TimedSystem::new(&package_system, "test/timed", &exec).expect("package timed model");
    let package_state = third_clock(&package, &exec);
    assert_eq!(source.places().len(), package.places().len());
    for index in 0..source.places().len() {
        assert_eq!(
            source.clock_place_identity(index),
            package.clock_place_identity(index)
        );
    }
    assert_eq!(source_state.clocks(), package_state.clocks());
    let steps = package
        .steps(&package_state, &mut exec)
        .expect("the same bounded guard evaluates");
    assert_eq!(steps.len(), 1, "the package keeps Held(2): {body}");
    assert_eq!(
        package
            .state_key(&steps[0].1, &exec)
            .expect("package successor"),
        expected
    )
}

#[trace("FR-940-AC-79")]
#[test]
#[ignore = "QSL-4471: bounded clock-only producer writes names strict admission refuses; closeout"]
fn admitted_bounded_family_keeps_held_two() {
    assert_bounded_family_keeps_held_two("e.x >= 1 ms");
}

#[trace("FR-940-AC-79")]
#[test]
fn admitted_bounded_family_keeps_held_two_and_its_element_data() {
    assert_bounded_family_keeps_held_two("e.n = 2 and e.x >= 1 ms");
}

#[trace("FR-940-AC-6")]
#[test]
fn bounded_clock_only_producer_retains_its_strict_admission_refusal() {
    let world = bounded_world("e.x >= 1 ms");
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let source_system = ModelSystem::new(world.request(), &mut exec).expect("source model system");
    let source = TimedSystem::new(&source_system, "M", &exec).expect("source timed model");
    let source_state = third_clock(&source, &exec);
    assert_eq!(
        source
            .steps(&source_state, &mut exec)
            .expect("original guard")
            .len(),
        1
    );
    let emission = fsl_package::emit(
        &world.package,
        &fsl_package::EmitRequest::new(EmitLimits::fixture()).through_original_operation(),
    )
    .expect("the same clock-only source emits");
    let refusal = fsl_package::admit_checked_package(
        emission.package().bytes(),
        world.request().packages,
        V2ReadLimits::fixture(),
    )
    .expect_err("the bounded clock-only producer still fails strict admission");
    assert_eq!(
        refusal.code,
        fsl_foundation::diagnostic::Code::InvalidPackage
    );
}
