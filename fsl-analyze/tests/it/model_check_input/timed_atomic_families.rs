// SPDX-License-Identifier: AGPL-3.0-or-later
//! Atomic quantified guards preserve the original live-slot domain.

use super::*;
use fsl_eval::simulation::model::{ClockValuation, TimedState, TimedSystem};
use fsl_replay_base::test_support::fixture_rational;
use serde_json::{json, Value};

fn live_state(
    timed: &TimedSystem<'_, '_>,
    populated: bool,
    exec: &fsl_eval::context::EvalContext<'_>,
) -> TimedState {
    let initial = timed.initial(exec).expect("original snapshot admission");
    let [initial] = initial.as_slice() else {
        panic!("one original initial state")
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
    let mut live = Vec::new();
    for (index, place) in timed.places().iter().enumerate() {
        if timed
            .live(place, initial.discrete(), exec)
            .expect("live-place query")
        {
            let value = match place.slots() {
                [0] => 3_i64,
                [1] => 7_i64,
                other => panic!("original sequence slots: {other:?}"),
            };
            values[index] = fixture_rational(value, 1);
            live.push(value);
        }
    }
    assert_eq!(live, if populated { vec![3, 7] } else { Vec::new() });
    TimedState::new(
        initial.discrete().clone(),
        ClockValuation::new(values, exec.bounds(), exec.builder())
            .expect("fixture clock valuation"),
    )
}

#[trace("FR-940-AC-6", "FR-230-AC-70")]
#[test]
fn admitted_atomic_each_and_some_keep_live_slot_and_empty_semantics() {
    let mut document: Value =
        serde_json::from_slice(&crate::timed_world::timers_document(2, &[("send", &[])]))
            .expect("original Timer model");
    document["types"][1]["fields"]
        .as_array_mut()
        .expect("Call fields")
        .iter_mut()
        .find(|field| field["name"] == "ts")
        .expect("original Timer collection")["multiplicity"]
        .as_object_mut()
        .expect("collection multiplicity")
        .remove("upper");
    let document = serde_json::to_vec(&document).expect("unbounded Timer model");
    let timer = |number: &str| {
        json!({"record": {
            "type": crate::timed_world::ident("Timer"),
            "fields": {"n": {"integer": number}}
        }})
    };
    for (quantifier, populated, expected) in [
        ("forall", false, 1),
        ("forall", true, 0),
        ("exists", false, 0),
        ("exists", true, 1),
    ] {
        let timers = if populated {
            vec![timer("0"), timer("1")]
        } else {
            Vec::new()
        };
        let world = crate::timed_world::world_holding(
            &document, "",
            &format!("{DIRECT_DENSE}pre Atomic using v on M::Call::send {{ {quantifier}(e in self.ts: e.x < 5 ms) }}\n"),
            &json!({"ts": {"sequence": timers}}),
        );
        let root = crate::route::TestRoot::new();
        let mut exec = root.exec();
        let source_system =
            ModelSystem::new(world.request(), &mut exec).expect("source model system");
        let source = TimedSystem::new(&source_system, "M", &exec).expect("original timed model");
        let source_state = live_state(&source, populated, &exec);
        let source_steps = source
            .steps(&source_state, &mut exec)
            .expect("original atomic guard");
        assert_eq!(
            source_steps.len(),
            expected,
            "source {quantifier}, populated={populated}"
        );

        let handoff = timed_forms::admitted(&world);
        let bare = bare(&handoff);
        let roots = fsl_package::TimedModelNodes::from_admitted(
            bare.package(),
            exec.bounds(),
            exec.builder(),
        )
        .expect("admitted atomic guard rows");
        let binders: Vec<_> = roots
            .iter()
            .flat_map(|root| &root.guards)
            .flat_map(|guard| &guard.parts)
            .flat_map(|part| &part.binders)
            .collect();
        assert_eq!(binders.len(), 1, "one original authored family binder");
        let node = bare
            .package()
            .resolved_graph()
            .nodes
            .iter()
            .find(|node| &node.node_id == binders[0])
            .expect("the admitted binder node");
        let wire = serde_json::to_value(node).expect("binder wire facts");
        let name = wire["body"]["members"]
            .as_array()
            .expect("parameter body")
            .iter()
            .find(|member| member["name"] == "name")
            .expect("parameter name");
        assert_eq!(name["value"]["value"], "e", "the authored name survives");
        let mut budget = fsl_package::V2ReadLimits::fixture()
            .native_join_budget()
            .with_execution(exec.bounds(), exec.builder());
        let owner = PackageModelInput::of(
            &bare,
            world.request().packages,
            ModelNormalizationLimits::default(),
            &mut budget,
        )
        .expect("strictly admitted atomic family input");
        assert!(owner.input().source_package().is_none());
        let mut request = world.request();
        request.input = owner.input();
        let package_system = ModelSystem::new(request, &mut exec).expect("same admitted model");
        let package =
            TimedSystem::new(&package_system, "test/timed", &exec).expect("package timed model");
        let state = live_state(&package, populated, &exec);
        assert_eq!(source.places(), package.places(), "original clock places");
        for index in 0..source.places().len() {
            assert_eq!(
                source.clock_place_identity(index),
                package.clock_place_identity(index)
            );
        }
        assert_eq!(source_state.clocks(), state.clocks());
        let steps = package
            .steps(&state, &mut exec)
            .expect("same atomic family semantics");
        assert_eq!(
            steps.len(),
            expected,
            "package {quantifier}, populated={populated}"
        );
        for (source_step, package_step) in source_steps.iter().zip(&steps) {
            assert_eq!(
                source
                    .state_key(&source_step.1, &exec)
                    .expect("source successor"),
                package
                    .state_key(&package_step.1, &exec)
                    .expect("package successor")
            );
        }
    }
}
