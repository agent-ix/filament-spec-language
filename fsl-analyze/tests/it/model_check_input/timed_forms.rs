// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admitted timed inputs retain the source model's existing forms.

use super::*;
use crate::route::TestRoot;
use fsl_eval::simulation::model::TimedSystem;
use fsl_replay_base::test_support::prelude::*;

pub(super) fn admitted(world: &crate::timed_world::World) -> Handoff {
    let emission = fsl_package::emit(
        &world.package,
        &fsl_package::EmitRequest::new(EmitLimits::fixture()).through_original_operation(),
    )
    .expect("the original source operation emits");
    let admitted = fsl_package::admit_checked_package(
        emission.package().bytes(),
        world.request().packages,
        V2ReadLimits::fixture(),
    )
    .unwrap_or_else(|failure| {
        let wire: serde_json::Value =
            serde_json::from_slice(emission.package().bytes()).expect("emitted package JSON");
        let at = failure.pointer.as_deref().unwrap_or("");
        let target = wire.pointer(at).unwrap_or(&serde_json::Value::Null);
        panic!("strict admission: {failure:?}; refused body: {target}");
    });
    let identities = fsl_package::identity_rows(
        &emission,
        &admitted,
        &mut V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds()),
    )
    .expect("identities");
    let equality = fsl_package::equality_witness(
        &emission,
        &admitted,
        &mut V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds()),
    )
    .expect("equality");
    Handoff {
        admitted,
        identities,
        equality,
    }
}

#[trace("FR-940-AC-6", "FR-230-AC-54")]
#[test]
fn admitted_timed_clauses_compose_all_preconditions_and_postconditions() {
    let world = crate::timed_world::world(
        &crate::timed_world::document(&["x", "y"], &[("send", &["x", "y"])]),
        "",
        &format!(
            "{DIRECT_DENSE}\n\
        pre Lower using v on M::Call::send {{ self.x >= 1 ms }}\n\
        pre Upper using v on M::Call::send {{ self.x <= 2 ms }}\n\
        post Reset using v on M::Call::send {{ self.x = 0 ms }}\n\
        post ResetOther using v on M::Call::send {{ self.y = 0 ms }}\n"
        ),
    );
    let handoff = admitted(&world);
    let bare = bare(&handoff);
    let input = PackageModelInput::of_bounded(
        &bare,
        world.request().packages,
        ModelNormalizationLimits::default(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("composed package clauses");
    let mut request = world.request();
    request.input = input.input();
    let root = TestRoot::new();
    let mut exec = root.exec();
    let package = ModelSystem::new(request, &mut exec).expect("package system");
    let source = world.system();
    for (system, model) in [(&source, "M"), (&package, "test/timed")] {
        let timed = TimedSystem::new(system, model, &exec).expect("timed subject");
        let initial = timed.initial(&exec).expect("initial");
        assert_eq!(initial.len(), 1);
        for (delay, enabled) in [(0_i64, false), (1, true), (2, true), (3, false)] {
            let state = timed
                .delay(&initial[0], &fixture_rational(delay, 1), &mut exec)
                .expect("delay check")
                .expect("no invariant restricts delay");
            let steps = timed
                .steps(&state, &mut exec)
                .unwrap_or_else(|error| panic!("{model} at {delay}: {error:?}"));
            assert_eq!(!steps.is_empty(), enabled, "{model} at {delay}");
            let zero = fixture_rational(0, 1);
            for (_, next) in steps {
                assert!(
                    next.clocks().values().iter().all(|value| value == &zero),
                    "both postconditions compose"
                );
            }
        }
    }
}

#[trace("FR-940-AC-6", "FR-230-AC-53")]
#[test]
fn admitted_urgencies_preserve_the_source_delay_boundary() {
    for declaration in [
        "urgent Busy when { self.phase = 0 };",
        "urgent Prompt M::Call::send;",
    ] {
        let world = crate::timed_world::world(
            &crate::timed_world::document(&["x"], &[("send", &[])]),
            "",
            &format!("{DIRECT_DENSE}{declaration}\n"),
        );
        let handoff = admitted(&world);
        let bare = bare(&handoff);
        let input = PackageModelInput::of_bounded(
            &bare,
            world.request().packages,
            ModelNormalizationLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("urgency input");
        let mut request = world.request();
        request.input = input.input();
        let root = TestRoot::new();
        let mut exec = root.exec();
        let package = ModelSystem::new(request, &mut exec).expect("package system");
        let source = world.system();
        for (system, model) in [(&source, "M"), (&package, "test/timed")] {
            let timed = TimedSystem::new(system, model, &exec).expect("timed subject");
            let initial = timed.initial(&exec).expect("initial");
            assert_eq!(initial.len(), 1);
            assert!(
                timed
                    .delay(&initial[0], &fixture_rational(1, 1), &mut exec)
                    .expect("delay check")
                    .is_none(),
                "{declaration}: {model}"
            );
        }
    }
}

#[trace("FR-940-AC-78")]
#[test]
fn admitted_bounded_slot_clocks_keep_their_places_and_valuations() {
    let world = crate::timed_world::world_holding(
        &crate::timed_world::timers_document(2, &[("send", &["ts"])]),
        "",
        &format!("{DIRECT_DENSE}pre Slot using v on M::Call::send {{ 1 < size(self.ts) }}\npost ResetSlot using v on M::Call::send {{ size(self.ts) = 2 and self.ts[1].x = 0 ms }}\n"),
        &serde_json::json!({"ts": {"sequence": [
            {"record": {"type": crate::timed_world::ident("Timer"), "fields": {"n": {"integer": "0"}}}},
            {"record": {"type": crate::timed_world::ident("Timer"), "fields": {"n": {"integer": "1"}}}}
        ]}}),
    );
    let handoff = admitted(&world);
    let bare = bare(&handoff);
    let input = PackageModelInput::of_bounded(
        &bare,
        world.request().packages,
        ModelNormalizationLimits::default(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("slot clock input");
    let mut request = world.request();
    request.input = input.input();
    let root = TestRoot::new();
    let mut exec = root.exec();
    let package = ModelSystem::new(request, &mut exec).expect("package system");
    let source = world.system();
    let source = TimedSystem::new(&source, "M", &exec).expect("source timed");
    let package = TimedSystem::new(&package, "test/timed", &exec).expect("package timed");
    assert_eq!(source.places().len(), 2);
    assert_eq!(package.places().len(), 2);
    for index in 0..2 {
        assert_eq!(
            source.clock_place_identity(index),
            package.clock_place_identity(index)
        );
    }
    let initial = package.initial(&exec).expect("package initial");
    assert_eq!(initial.len(), 1);
    assert_eq!(
        initial[0].clocks().values(),
        &[fixture_rational(0, 1), fixture_rational(0, 1)]
    );
    let outcomes = [&source, &package].map(|timed| {
        let initial = timed.initial(&exec).expect("initial slot clocks");
        let delayed = timed
            .delay(&initial[0], &fixture_rational(1, 1), &mut exec)
            .expect("delay check")
            .expect("delay is admitted");
        let steps = timed.steps(&delayed, &mut exec).unwrap_or_else(|cause| {
            panic!("{} fixed slot reset: {cause:?}", timed.model().model())
        });
        // The frame grants two elements with four data values each.
        assert_eq!(steps.len(), 16);
        for (_, next) in &steps {
            assert_eq!(
                next.clocks().values(),
                &[fixture_rational(1, 1), fixture_rational(0, 1),]
            );
        }
        steps
            .into_iter()
            .map(|(_, next)| {
                timed
                    .state_key(&next, &exec)
                    .expect("canonical timed outcome")
            })
            .collect::<Vec<_>>()
    });
    assert_eq!(outcomes[0], outcomes[1]);
}

#[trace("FR-940-AC-6", "FR-230-AC-3")]
#[test]
fn admitted_tick_input_preserves_its_selected_operation_and_period() {
    let world = crate::timed_world::world(
        &crate::timed_world::document(&[], &[("tick", &[])]), "",
        "dimension Time; unit ms : Time = rational(1,1); time M tick M::Call::tick period 5 ms unit ms;",
    );
    let handoff = admitted(&world);
    let bare = bare(&handoff);
    let input = PackageModelInput::of_bounded(
        &bare,
        world.request().packages,
        ModelNormalizationLimits::default(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("tick input");
    let source = ModelCheckInput::source(&world.package);
    let package = input.input();
    assert_eq!(source.time_sources.len(), 1);
    assert_eq!(package.time_sources.len(), 1);
    assert_eq!(
        source.time_sources[0].source(),
        package.time_sources[0].source()
    );
    assert_eq!(
        source.time_sources[0].tick_operation_key(),
        package.time_sources[0].tick_operation_key()
    );
}
