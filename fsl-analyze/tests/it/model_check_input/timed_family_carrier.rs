// SPDX-License-Identifier: AGPL-3.0-or-later
//! A universal family preserves the disjunction inside each live slot's body.

use super::*;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{ClockValuation, TimedState, TimedSystem};
use fsl_replay_base::test_support::prelude::*;
use serde_json::{json, Value};

fn mixed_live_clocks(timed: &TimedSystem<'_, '_>, ctx: &EvalContext<'_>) -> TimedState {
    let mut initial = timed
        .initial(ctx)
        .expect("the original finite initial domain");
    assert_eq!(initial.len(), 1, "one original snapshot state");
    let initial = initial.remove(0);
    let mut values: Vec<_> = initial
        .clocks()
        .values()
        .iter()
        .map(|value| {
            value
                .checked_copy(ctx.bounds(), ctx.builder())
                .expect("the original clock value fits fixture limits")
        })
        .collect();
    let mut selected = Vec::new();
    for (index, place) in timed.places().iter().enumerate() {
        if timed
            .live(place, initial.discrete(), ctx)
            .expect("the live-place query fits bounds")
        {
            let value = match place.slots() {
                [0] => 3_i64,
                [1] => 9_i64,
                other => panic!("only the two original collection slots are live: {other:?}"),
            };
            values[index] = fixture_rational(value, 1);
            selected.push(value);
        }
    }
    assert_eq!(selected, [3, 9], "both original live clocks are selected");
    let (discrete, _) = initial.into_parts();
    TimedState::new(
        discrete,
        ClockValuation::new(values, ctx.bounds(), ctx.builder())
            .expect("the mixed clock valuation fits fixture bounds"),
    )
}

#[trace("FR-940-AC-6", "FR-230-AC-77")]
#[test]
#[ignore = "QSL-4631: grouped timed guard-family carrier qualification awaits its IR/FSL intake"]
fn admitted_unbounded_family_preserves_disjunctive_body_at_each_live_slot() {
    let mut document: Value =
        serde_json::from_slice(&crate::timed_world::timers_document(2, &[("send", &[])]))
            .expect("the genuine Timer domain document");
    let fields = document["types"][1]["fields"]
        .as_array_mut()
        .expect("Call fields");
    fields
        .iter_mut()
        .find(|field| field["name"] == "ts")
        .expect("the original Timer collection")["multiplicity"]
        .as_object_mut()
        .expect("collection multiplicity")
        .remove("upper");
    let timer = |number: &str| {
        json!({"record": {
            "type": crate::timed_world::ident("Timer"),
            "fields": {"n": {"integer": number}}
        }})
    };
    let world = crate::timed_world::world_holding(
        &serde_json::to_vec(&document).expect("the unbounded Timer domain"),
        "",
        &format!(
            "{DIRECT_DENSE}pre Mixed using v on M::Call::send {{ forall(e in self.ts: e.x < 5 ms or e.x > 7 ms) }}\n"
        ),
        &json!({"ts": {"sequence": [timer("0"), timer("1")]}}),
    );
    let source_fixture = FixtureContext::new();
    let mut source_ctx = fsl_replay_spine::route::route_ctx(
        source_fixture.bounds(),
        filament_eval::StorageLimits::default(),
    );
    let source_system =
        ModelSystem::new(world.request(), &mut source_ctx).expect("source model system");
    let source = TimedSystem::new(&source_system, "M", &source_ctx).expect("source timed family");
    let source_state = mixed_live_clocks(&source, &source_ctx);
    let live = source
        .places()
        .iter()
        .enumerate()
        .filter(|(_, place)| {
            source
                .live(place, source_state.discrete(), &source_ctx)
                .expect("the source live-place query fits bounds")
        })
        .map(|(index, _)| &source_state.clocks().values()[index])
        .collect::<Vec<_>>();
    let five = fixture_rational(5, 1);
    let seven = fixture_rational(7, 1);
    assert!(
        !live.iter().all(|value| fixture_less(value, &five))
            && !live.iter().all(|value| fixture_less(&seven, value)),
        "neither uniform alternative holds across the two live clocks"
    );
    let source_steps = source
        .steps(&source_state, &mut source_ctx)
        .expect("original family guard");
    assert_eq!(
        source_steps.len(),
        1,
        "each slot satisfies its own alternative"
    );

    let handoff = timed_forms::admitted(&world);
    let bare = bare(&handoff);
    let package_fixture = FixtureContext::new();
    let mut package_ctx = fsl_replay_spine::route::route_ctx(
        package_fixture.bounds(),
        filament_eval::StorageLimits::default(),
    );
    let mut budget = fsl_package::V2ReadLimits::fixture()
        .native_join_budget()
        .with_execution(package_ctx.bounds(), package_ctx.builder());
    let input = PackageModelInput::of(
        &bare,
        world.request().packages,
        ModelNormalizationLimits::default(),
        &mut budget,
    )
    .expect("strict admitted package retains the original family body");
    let mut request = world.request();
    request.input = input.input();
    let package_system = ModelSystem::new(request, &mut package_ctx).expect("package model system");
    let package = TimedSystem::new(&package_system, "test/timed", &package_ctx)
        .expect("admitted timed family");
    assert_eq!(package.places().len(), source.places().len());
    for index in 0..source.places().len() {
        assert_eq!(
            package.clock_place_identity(index),
            source.clock_place_identity(index),
            "the quantified body retains each original place identity"
        );
    }
    let package_state = mixed_live_clocks(&package, &package_ctx);
    assert_eq!(
        package_state.clocks().values(),
        source_state.clocks().values()
    );
    let package_steps = package
        .steps(&package_state, &mut package_ctx)
        .expect("admitted family guard");
    assert_eq!(
        package_steps.len(),
        source_steps.len(),
        "package preserves the mixed per-slot alternatives"
    );
    assert_eq!(package_steps.len(), 1);
    assert_eq!(
        package_steps[0].1.clocks().values(),
        source_steps[0].1.clocks().values()
    );
}
