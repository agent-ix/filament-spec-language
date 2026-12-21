// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admitted operation Clock parameters use the original frame-scoped ranges.

use super::*;
use fsl_eval::simulation::model::TimedSystem;
use fsl_replay_base::test_support::prelude::*;
use serde_json::{json, Value};

fn document(parameters: &[&str], receiver_only: bool, writes: bool) -> Vec<u8> {
    let mut document: Value =
        serde_json::from_slice(&crate::timed_world::document(&["x"], &[("work", &["x"])]))
            .expect("timed model document");
    let operation = &mut document["types"][1]["operations"][0];
    operation["params"] = json!(parameters
        .iter()
        .map(|name| {
            let mut parameter = crate::timed_world::boolean_parameter("work", name);
            parameter["typeRef"] = json!("ix://filament/native/Clock");
            parameter
        })
        .collect::<Vec<_>>());
    if receiver_only || !writes {
        operation["frame"]["modifies"] = json!([]);
    }
    if receiver_only {
        operation["frame"]["modifies_receiver"] = json!([crate::timed_world::ident("Call/x")]);
    }
    serde_json::to_vec(&document).expect("Clock operation model")
}

#[trace("FR-940-AC-6", "FR-230-AC-13", "FR-230-AC-16", "FR-230-AC-54")]
#[test]
#[ignore = "QSL-4642: frame-scoped Clock parameter carrier qualification awaits the fixed Contract IR pin"]
// Contract IR currently requires a value binder for non-value Clock parameters.
fn admitted_clock_parameters_preserve_each_frame_scoped_instance() {
    for (parameters, receiver_only, clause, expected, resets) in [
        (
            vec!["c"],
            false,
            "post Work using v on M::Call::work { c = 0 ms }",
            4,
            true,
        ),
        (
            vec!["c"],
            true,
            "post Work using v on M::Call::work { c = 0 ms }",
            2,
            true,
        ),
        (
            vec!["c"],
            false,
            "pre Work using v on M::Call::work { c >= 1 ms }",
            4,
            false,
        ),
        (
            vec!["c", "d"],
            false,
            "post Work using v on M::Call::work { c = 0 ms }",
            8,
            true,
        ),
    ] {
        let world = crate::timed_world::world_over(
            &document(&parameters, receiver_only, resets),
            "",
            &format!("{DIRECT_DENSE}{clause}\n"),
            &["c1", "c2"],
        );
        let handoff = super::timed_forms::admitted(&world);
        let bare = bare(&handoff);
        let owner = PackageModelInput::of(
            &bare,
            world.request().packages,
            ModelNormalizationLimits::default(),
            &mut fsl_package::V2ReadLimits::fixture().native_join_budget,
        )
        .expect("admitted Clock parameter input");
        let source = ModelSystem::new(world.request(), &mut crate::route::TestRoot::new().exec())
            .expect("original source model");
        let mut request = world.request();
        request.input = owner.input();
        let package = ModelSystem::new(request, &mut crate::route::TestRoot::new().exec())
            .expect("same selected package model");
        let root = crate::route::TestRoot::new();
        let mut exec = root.exec();
        let source = TimedSystem::new(&source, "M", &exec).expect("source timed subject");
        let package =
            TimedSystem::new(&package, "test/timed", &exec).expect("package timed subject");
        let outcomes = [&source, &package].map(|timed| {
            let initial = timed.initial(&mut exec).expect("initial state");
            assert_eq!(initial.len(), 1);
            if !resets {
                assert!(timed
                    .steps(&initial[0], &mut exec)
                    .expect("initial guard")
                    .is_empty());
            }
            let delayed = timed
                .delay(&initial[0], &fixture_rational(2, 1), &mut exec)
                .expect("delay check")
                .expect("no invariant restricts delay");
            let steps = timed
                .steps(&delayed, &mut exec)
                .expect("parameter-bound steps");
            assert_eq!(
                steps.len(),
                expected,
                "{clause}, receiver_only={receiver_only}"
            );
            steps
                .into_iter()
                .map(|(step, next)| {
                    assert_eq!(step.transition().arguments().len(), parameters.len());
                    assert!(step
                        .transition()
                        .arguments()
                        .iter()
                        .all(|argument| argument.contains("clock_place")));
                    assert_eq!(
                        next.clocks()
                            .values()
                            .iter()
                            .filter(|value| value.is_zero())
                            .count(),
                        usize::from(resets)
                    );
                    (
                        step.transition().arguments().to_vec(),
                        timed
                            .state_key(&next, &exec)
                            .expect("canonical timed state"),
                    )
                })
                .collect::<Vec<_>>()
        });
        assert_eq!(
            outcomes[0], outcomes[1],
            "{clause}, receiver_only={receiver_only}"
        );
    }
}
