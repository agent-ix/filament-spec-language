// SPDX-License-Identifier: AGPL-3.0-or-later
//! A universal family preserves the disjunction inside each live slot's body.

use super::*;
use filament_exact::{Integer, Rational};
use fsl_eval::simulation::model::{ClockValuation, TimedState, TimedSystem};
use serde_json::{json, Value};

fn mixed_live_clocks(
    timed: &TimedSystem<'_, '_>,
    exec: &fsl_eval::context::EvalContext<'_>,
) -> TimedState {
    let initial = timed
        .initial(exec)
        .expect("the original finite initial domain");
    let [initial] = initial.as_slice() else {
        panic!("one original snapshot state");
    };
    let mut values = initial.clocks().values().to_vec();
    let mut selected = Vec::new();
    for (index, place) in timed.places().iter().enumerate() {
        if timed.live(place, initial.discrete()) {
            let value = match place.slots() {
                [0] => 3_i64,
                [1] => 9_i64,
                other => panic!("only the two original collection slots are live: {other:?}"),
            };
            values[index] = Rational::from_integer(Integer::from(value));
            selected.push(value);
        }
    }
    assert_eq!(selected, [3, 9], "both original live clocks are selected");
    TimedState::new(initial.discrete().clone(), ClockValuation::new(values))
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
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let source_system = world.system();
    let source = TimedSystem::new(&source_system, "M", &exec).expect("source timed family");
    let source_state = mixed_live_clocks(&source, &exec);
    let live = source
        .places()
        .iter()
        .enumerate()
        .filter(|(_, place)| source.live(place, source_state.discrete()))
        .map(|(index, _)| &source_state.clocks().values()[index])
        .collect::<Vec<_>>();
    let five = Rational::from_integer(Integer::from(5_i64));
    let seven = Rational::from_integer(Integer::from(7_i64));
    assert!(
        !live.iter().all(|value| **value < five) && !live.iter().all(|value| **value > seven),
        "neither uniform alternative holds across the two live clocks"
    );
    let source_steps = source
        .steps(&source_state, &mut exec)
        .expect("original family guard");
    assert_eq!(
        source_steps.len(),
        1,
        "each slot satisfies its own alternative"
    );

    let handoff = timed_forms::admitted(&world);
    let bare = bare(&handoff);
    let input = PackageModelInput::of(
        &bare,
        world.request().packages,
        ModelNormalizationLimits::default(),
    )
    .expect("strict admitted package retains the original family body");
    let mut request = world.request();
    request.input = input.input();
    let package_system = ModelSystem::new(request, &mut exec).expect("package model system");
    let package =
        TimedSystem::new(&package_system, "test/timed", &exec).expect("admitted timed family");
    assert_eq!(package.places().len(), source.places().len());
    for index in 0..source.places().len() {
        assert_eq!(
            package.clock_place_identity(index),
            source.clock_place_identity(index),
            "the quantified body retains each original place identity"
        );
    }
    let package_state = mixed_live_clocks(&package, &exec);
    assert_eq!(
        package_state.clocks().values(),
        source_state.clocks().values()
    );
    let package_steps = package
        .steps(&package_state, &mut exec)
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
