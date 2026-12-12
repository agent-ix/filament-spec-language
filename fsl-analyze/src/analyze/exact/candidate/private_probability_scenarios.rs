// SPDX-License-Identifier: AGPL-3.0-or-later
//! Named native setups for assertions that belong to private producer algorithms.
#![cfg(all(test, feature = "test-support"))]

use super::NativeProbabilityOperations;
use crate::timed_world::{self, World};
use fsl_replay::{
    DigitalProductKeyInput, DigitalTail, NativeRegionKey, ProbabilityDocumentError,
    ProbabilityProductKey, RegionKey,
};
use ix_trace_rs::trace;
use serde_json::{json, Value};

mod digital;
mod general;

fn native_digital_monitor(
    monitor: Value,
) -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
    fsl_replay::digital_probability_product_key(DigitalProductKeyInput {
        binding: None,
        discrete: json!([]),
        unit: json!(["unit", "second"]),
        scale: 1,
        clocks: Vec::new(),
        deadline: None,
        tail: DigitalTail::Running,
        monitor: Some(monitor.into()),
        accumulator: None,
        pending: None,
        elapsed: None,
        window: None,
    })
    .map_err(ProbabilityDocumentError::from)
}

fn native_region_monitor(
    monitor: Value,
) -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
    RegionKey {
        binding: None,
        discrete: json!([]),
        unit: json!(["unit", "second"]),
        scale: 1,
        clocks: Vec::new(),
        claim_clocks: Vec::new(),
        tail: DigitalTail::Running,
        monitor: Some(monitor.into()),
        accumulator: None,
        pending: None,
        corner: None,
    }
    .encode()
    .map_err(ProbabilityDocumentError::from)
}

fn run(name: &str, fixtures: &[(&World, &str, bool)]) {
    let indexed = fixtures
        .iter()
        .enumerate()
        .map(|(index, (world, claim, bound))| (index, *world, *claim, *bound))
        .collect::<Vec<_>>();
    run_indexed(name, &indexed);
}

fn run_indexed(name: &str, fixtures: &[(usize, &World, &str, bool)]) {
    fsl_engine_probabilistic::exact_probabilistic::assert_private_probability_scenario(
        name,
        |index| {
            let &(_, world, claim, bound) = fixtures
                .iter()
                .find(|(at, _, _, _)| *at == index)
                .expect("the original fixture variant is supplied");
            (
                world.request(),
                crate::test_claims::claim_ref(world.package.checker_record(), claim),
                bound.then(|| world.reference("c")),
            )
        },
        timed_world::METER,
        fsl_engine_probabilistic::exact_probabilistic::ExactProbLimits::default(),
        NativeProbabilityOperations,
        native_digital_monitor,
        native_region_monitor,
    )
    .expect("the named private producer scenario executes");
}

fn delay_class_world(laws: &str) -> World {
    timed_world::world(
        &timed_world::document(
            &["x"],
            &[("pulse", &["x"]), ("other", &["x"])],
        ),
        "profile ev = \"filament.temporal.timed/v1\";\n",
        &format!(
            "{}\
            pre Pulse using v on M::Call::pulse {{ self.x >= 1 ms }}\n\
            post Pulsed using v on M::Call::pulse {{ self.x = 0 ms }}\n\
            pre Other using v on M::Call::other {{ self.x >= 1 ms }}\n\
            post Othered using v on M::Call::other {{ self.x = 0 ms }}\n\
            {laws}\n\
            probabilistic Q using ev on M over (c: M::Call) under every scheduler on origin {{ \
            quantile rational(1,2) of (elapsed from holds(c.inflight) until holds(c.late) within 4 ms) >= 1 ms }}",
            timed_world::DENSE,
        ),
    )
}

const PULSE: &str = "delay M::Call::pulse ~ discrete { 1 ms: 1 };";

#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn a_deep_monitor_key_is_keyed_and_dropped_on_a_small_stack() {
    run(
        "a_deep_monitor_key_is_keyed_and_dropped_on_a_small_stack",
        &[],
    );
}
const BOTH: &str = "delay M::Call::pulse ~ discrete { 1 ms: 1 };\n\
    delay M::Call::other ~ discrete { 2 ms: 1 };";

fn current_ready_world() -> World {
    let mut document: Value = serde_json::from_slice(&timed_world::document(
        &["x"],
        &[
            ("a", &["late", "retried"]),
            ("b", &["phase"]),
            ("resume", &["phase"]),
            ("later", &[]),
        ],
    ))
    .unwrap();
    document["types"][1]["operations"][0]["params"] =
        json!([timed_world::boolean_parameter("a", "which")]);
    let body = format!("{}\n\
        pre A using v on M::Call::a {{ self.phase = 0 }}\n\
        post TookA using v on M::Call::a {{ self.late = (pre(self.late) or not which) and self.retried = (pre(self.retried) or which) }}\n\
        pre B using v on M::Call::b {{ true }}\n\
        post TookB using v on M::Call::b {{ self.phase = 1 }}\n\
        pre Resume using v on M::Call::resume {{ true }}\n\
        post Resumed using v on M::Call::resume {{ self.phase = 0 }}\n\
        pre Later using v on M::Call::later {{ self.x >= 0 ms }}\n\
        post LaterSame using v on M::Call::later {{ true }}\n\
        delay M::Call::a ~ discrete {{ 1 ms: 1 }};\n\
        delay M::Call::b ~ discrete {{ 1 ms: 1 }};\n\
        delay M::Call::resume ~ discrete {{ 1 ms: 1 }};\n\
        delay M::Call::later ~ discrete {{ 2 ms: 1 }};\n\
        workload Zero on M {{ weight Call::a = 0; weight Call::b = 0; weight Call::resume = 0; weight Call::later = 7; }}\n\
        workload Unit on M {{ weight Call::a = 1; weight Call::b = 1; weight Call::resume = 0; weight Call::later = 7; }}\n\
        workload Mixed on M {{ weight Call::a = 0; weight Call::b = 1; weight Call::resume = 0; weight Call::later = 7; }}\n\
        probabilistic Q using inf on M under Unit on origin {{\
        long_run_fraction holds(true) weighted by delay <= rational(1,2) }}\n",
        timed_world::DENSE);
    timed_world::world(
        &serde_json::to_vec(&document).unwrap(),
        crate::timed_hand_models::PROFILES,
        &body,
    )
}

#[trace("FR-204-AC-20", "FR-204-AC-45", "FSpec-FR-725-AC-20")]
#[test]
fn current_ready_zero_and_unit_keep_two_original_a_denominators_after_a_native_post() {
    let legacy = current_ready_world();
    let admitted = current_ready_world();
    run(
        "current_ready_zero_and_unit_keep_two_original_a_denominators_after_a_native_post",
        &[(&legacy, "Q", false), (&admitted, "Q", false)],
    );
}

#[trace("FR-204-AC-20", "FSpec-FR-725-AC-20")]
#[test]
fn current_ready_positive_exhaustion_and_native_disable_reenable_preserve_due_order() {
    let world = current_ready_world();
    run(
        "current_ready_positive_exhaustion_and_native_disable_reenable_preserve_due_order",
        &[(&world, "Q", false)],
    );
}

#[trace("FR-204-AC-20")]
#[test]
fn current_ready_rejects_enabled_foreign_parameter_identity_of_the_same_operation() {
    let world = current_ready_world();
    run(
        "current_ready_rejects_enabled_foreign_parameter_identity_of_the_same_operation",
        &[(&world, "Q", false)],
    );
}

#[trace("FR-204-AC-45", "FR-877-AC-10")]
#[test]
fn current_ready_preserves_original_storage_work_and_first_cancel_prefixes() {
    let worlds = (0..3).map(|_| current_ready_world()).collect::<Vec<_>>();
    let fixtures = worlds
        .iter()
        .map(|world| (world, "Q", false))
        .collect::<Vec<_>>();
    run(
        "current_ready_preserves_original_storage_work_and_first_cancel_prefixes",
        &fixtures,
    );
}

#[trace("FR-187-AC-3", "FR-204-AC-20", "FR-204-AC-45")]
#[test]
fn potential_enabled_retains_later_mixed_draws_until_positive_selection() {
    let plain = timed_world::mixed_due_draw_world(crate::timed_hand_models::PROFILES, false);
    let reset = timed_world::mixed_due_draw_world(crate::timed_hand_models::PROFILES, true);
    run(
        "potential_enabled_retains_later_mixed_draws_until_positive_selection",
        &[(&plain, "Law", false), (&reset, "Law", false)],
    );
}

#[trace("FR-204-AC-20")]
#[test]
fn potential_enabled_zero_suppressed_or_unselected_mixed_identity_can_be_disabled() {
    let world = timed_world::mixed_due_draw_world(crate::timed_hand_models::PROFILES, false);
    run(
        "potential_enabled_zero_suppressed_or_unselected_mixed_identity_can_be_disabled",
        &[(&world, "Law", false)],
    );
}

#[trace("FR-187-AC-3", "FR-204-AC-20", "FR-204-AC-43")]
#[test]
fn potential_enabled_preserves_two_native_posts_and_selected_workload_refuses_them() {
    let body = format!(
        "{}\n\
        pre Fork using v on M::Call::fork {{ self.x >= 0 ms }}\n\
        post Forked using v on M::Call::fork {{ true }}\n\
        workload W on M {{ weight Call::fork = 1; }}\n\
        probabilistic Q using inf on M under W on origin {{\
        long_run_fraction holds(true) weighted by delay <= rational(1,2) }}\n",
        timed_world::DENSE
    );
    let world = timed_world::world(
        &timed_world::document(&["x"], &[("fork", &["late"])]),
        crate::timed_hand_models::PROFILES,
        &body,
    );
    run(
        "potential_enabled_preserves_two_native_posts_and_selected_workload_refuses_them",
        &[(&world, "Q", false)],
    );
}

#[trace("FR-204-AC-45", "FR-877-AC-10")]
#[test]
fn potential_enabled_and_selected_validation_preserve_original_stop_prefixes() {
    let worlds = (0..6)
        .map(|_| timed_world::mixed_due_draw_world(crate::timed_hand_models::PROFILES, false))
        .collect::<Vec<_>>();
    let fixtures = worlds
        .iter()
        .map(|world| (world, "Law", false))
        .collect::<Vec<_>>();
    run(
        "potential_enabled_and_selected_validation_preserve_original_stop_prefixes",
        &fixtures,
    );
}

fn skew_world(form: &str) -> World {
    crate::timed_hand_models::skew(&crate::timed_hand_models::every(
        "Probe",
        &format!("quantile 0.5 of (elapsed from holds(c.inflight) until holds(c.late) within 4 ms) {form}"),
    ))
}

#[trace("FR-877-AC-7")]
#[test]
fn producer_skew_derives_all_six_raw_cdf_extrema() {
    let one = skew_world("<= 1 ms");
    let one_half = skew_world("<= 1.5 ms");
    let upper = skew_world(">= 1.5 ms");
    run(
        "producer_skew_derives_all_six_raw_cdf_extrema",
        &[
            (&one, "Probe", false),
            (&one_half, "Probe", false),
            (&upper, "Probe", false),
        ],
    );
}

#[trace("FR-877-AC-9", "FR-877-AC-10")]
#[test]
fn finite_paths_reserves_working_storage_before_materializing_a_tree() {
    let world = skew_world("<= 1 ms");
    run(
        "finite_paths_reserves_working_storage_before_materializing_a_tree",
        &[(&world, "Probe", false)],
    );
}

#[trace("FR-877-AC-10")]
#[test]
fn finite_paths_preserves_cancellation_and_work_limits() {
    let world = skew_world("<= 1 ms");
    run(
        "finite_paths_preserves_cancellation_and_work_limits",
        &[(&world, "Probe", false)],
    );
}

#[trace("FR-204-AC-45")]
#[test]
fn paid_delay_class_preserves_the_existing_owner() {
    let free = delay_class_world("");
    let mixed = delay_class_world(PULSE);
    let given = delay_class_world(BOTH);
    run(
        "paid_delay_class_preserves_the_existing_owner",
        &[
            (&free, "Q", false),
            (&mixed, "Q", false),
            (&given, "Q", false),
        ],
    );
}

#[trace("FR-204-AC-45")]
#[test]
fn paid_delay_class_cannot_reset_spent_work_storage_or_cancellation() {
    let work = delay_class_world(BOTH);
    let storage = delay_class_world(BOTH);
    let cancelled = delay_class_world(BOTH);
    run(
        "paid_delay_class_cannot_reset_spent_work_storage_or_cancellation",
        &[
            (&work, "Q", false),
            (&storage, "Q", false),
            (&cancelled, "Q", false),
        ],
    );
}
