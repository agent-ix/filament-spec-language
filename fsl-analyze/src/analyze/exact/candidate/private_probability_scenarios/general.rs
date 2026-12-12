// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original native fixtures for private General source assertions.

use super::*;

fn transition_world() -> crate::timed_world::World {
    let package = crate::timed_world::document(&["x"], &[("copy", &[])]);
    let body = format!(
        "{}\npre Copy using v on M::Call::copy {{ self.x >= 0 ms }}\n\
             post Copied using v on M::Call::copy {{ true }}\n\
             probabilistic Q using inf on M over (c: M::Call) under every scheduler on origin {{\
             long_run_fraction holds(c.x <= 1 ms) weighted by delay <= rational(1,2) }}\n",
        crate::timed_world::DENSE,
    );
    let world = crate::timed_world::world(
        &package,
        "profile inf = \"filament.temporal.infinite-trace/v1\";\n",
        &body,
    );
    world
}

fn observation_world() -> crate::timed_world::World {
    let package = crate::timed_world::document(&["x"], &[("observe", &[])]);
    let body = format!(
        "{}\n\
            pre Observe using v on M::Call::observe {{ self.x = 2 ms }}\n\
            post Observed using v on M::Call::observe {{ true }}\n\
            probabilistic Q using inf on M over (c: M::Call) under every scheduler on origin {{\
            long_run_fraction holds(c.x <= 1 ms) weighted by delay <= rational(1,2) }}\n",
        crate::timed_world::DENSE
    );
    let world = crate::timed_world::world(
        &package,
        "profile inf = \"filament.temporal.infinite-trace/v1\";\n",
        &body,
    );
    world
}

fn planner_world(operations: &[(&str, &str)], declarations: &str) -> crate::timed_world::World {
    let names = operations
        .iter()
        .map(|(name, _)| (*name, &[][..]))
        .collect::<Vec<_>>();
    let package = crate::timed_world::document(&["x"], &names);
    let mut body = crate::timed_world::DENSE.to_owned();
    for (name, guard) in operations {
        body.push_str(&format!("\npre P_{name} using v on M::Call::{name} {{ {guard} }}\npost Q_{name} using v on M::Call::{name} {{ true }}\n"));
    }
    body.push_str(declarations);
    body.push_str("probabilistic Q using inf on M over (c: M::Call) under every scheduler on origin { long_run_fraction holds(c.x <= 1 ms) weighted by delay <= rational(1,2) }\n");
    let world = crate::timed_world::world(
        &package,
        "profile inf = \"filament.temporal.infinite-trace/v1\";\n",
        &body,
    );
    world
}

// a_dead_corner fixture0 and1 original parameters:
// invariant Bound x<=3; fixture0 [(again,x=0),(up,x>1)], fixture1 [(up,x>1)].
// native_given_fire fixture0 original [(a,x>0 and x<1),(g,true)] plus delay g1ms.
// cannot_drop_loser fixture0 [(early,x=1),(later,x=2)] no declarations.
// keeps_forced_ties fixture0 [(a,x=1),(b,x=1)] no declarations.

fn known_intern_world() -> crate::timed_world::World {
    crate::timed_world::general_workload_waiting_lock_with_branch_delay_world(
        0,
        ">= rational(3,4)",
        "<= rational(3,4)",
    )
}

fn window_law_world(case: u8) -> crate::timed_world::World {
    crate::timed_world::general_workload_waiting_lock_with_branch_delay_world(
        u64::from(case == 1),
        ">= rational(3,4)",
        "<= rational(3,4)",
    )
}

fn clock_world(multiple: bool) -> crate::timed_world::World {
    let modified: &[&str] = if multiple {
        &["x", "y", "phase", "late"]
    } else {
        &["x", "y", "phase"]
    };
    let mut document: serde_json::Value = serde_json::from_slice(&crate::timed_world::document(
        &["x", "y"],
        &[("choose", modified)],
    ))
    .unwrap();
    let mut clock = crate::timed_world::boolean_parameter("choose", "c");
    clock["typeRef"] = serde_json::json!("ix://filament/native/Clock");
    document["types"][1]["operations"][0]["params"] = serde_json::json!([
        clock,
        crate::timed_world::boolean_parameter("choose", "hit"),
        crate::timed_world::boolean_parameter("choose", "which"),
    ]);
    let phase = if multiple {
        "self.phase = 1"
    } else {
        "(if hit then self.phase = 1 else self.phase = 2)"
    };
    let body = format!(
        "{}\n\
            pre Choose using v on M::Call::choose {{ true }}\n\
            post Chosen using v on M::Call::choose {{ {phase} and c = 0 ms }}\n\
            time invariant Good when {{ self.phase = 1 }} {{ self.x <= 1 ms }}\n\
            time invariant Blocked when {{ self.phase = 2 }} {{ self.y <= 0 ms }}\n\
            random M::Call::choose(hit) ~ {{ true: 1, false: 1 }};\n\
            workload W on M {{ weight Call::choose = 1; }}\n\
            probabilistic Q using inf on M under W on origin {{\
            long_run_fraction holds(true) weighted by delay <= rational(1,2) }}\n",
        crate::timed_world::DENSE
    );
    crate::timed_world::world(
        &serde_json::to_vec(&document).unwrap(),
        crate::timed_hand_models::PROFILES,
        &body,
    )
}

fn mixed_world() -> crate::timed_world::World {
    mixed_world_for("W", "")
}

pub(super) fn mixed_world_for(workload: &str, delays: &str) -> crate::timed_world::World {
    let mut document: serde_json::Value = serde_json::from_slice(&crate::timed_world::document(
        &["x"],
        &[("a", &["phase"]), ("b", &["phase"]), ("c", &["late"])],
    ))
    .unwrap();
    document["types"][1]["operations"][1]["params"] =
        serde_json::json!([crate::timed_world::boolean_parameter("b", "hit")]);
    let body = format!(
            "{}\n\
            pre A using v on M::Call::a {{ self.phase = 0 }}\n\
            post APost using v on M::Call::a {{ self.phase = 1 }}\n\
            pre B using v on M::Call::b {{ true }}\n\
            post BPost using v on M::Call::b {{ if pre(self.late) then self.phase = 3 else (if pre(self.phase) = 0 or hit then self.phase = 2 else self.phase = 3) }}\n\
            pre C using v on M::Call::c {{ true }}\n\
            post CPost using v on M::Call::c {{ self.late = true }}\n\
            time invariant Good when {{ self.phase = 2 }} {{ self.x <= 1 ms }}\n\
            time invariant Blocked when {{ self.phase = 3 }} {{ self.x <= 0 ms }}\n\
            random M::Call::b(hit) ~ {{ true: 1, false: 1 }};\n\
            {delays}workload W on M {{ weight Call::a = 1; weight Call::b = 1; weight Call::c = 1; }}\n\
            workload Quiet on M {{ weight Call::a = 1; weight Call::b = 0; weight Call::c = 1; }}\n\
            probabilistic Q using inf on M under {workload} on origin {{\
            long_run_fraction holds(true) weighted by delay <= rational(1,2) }}\n",
            crate::timed_world::DENSE
        );
    crate::timed_world::world(
        &serde_json::to_vec(&document).unwrap(),
        crate::timed_hand_models::PROFILES,
        &body,
    )
}

fn effect_world() -> crate::timed_world::World {
    crate::timed_world::world(
        &crate::timed_world::document(&["x"], &[("reset", &["x"]), ("noop", &[])]),
        crate::timed_hand_models::PROFILES,
        &format!(
            "{}\n\
                pre Reset using v on M::Call::reset {{ true }}\n\
                post ResetDone using v on M::Call::reset {{ self.x = 0 ms }}\n\
                pre Noop using v on M::Call::noop {{ true }}\n\
                post NoopDone using v on M::Call::noop {{ true }}\n\
                time invariant Cap when {{ self.phase = 2 }} {{ self.x <= 1 ms }}\n\
                workload W on M {{ weight Call::reset = 1; weight Call::noop = 1; }}\n\
                probabilistic Q using inf on M under W on origin {{\
                long_run_fraction holds(true) weighted by delay <= rational(1,2) }}\n",
            crate::timed_world::DENSE
        ),
    )
}

fn copy_history_world() -> crate::timed_world::World {
    let world = crate::timed_world::general_original_share_world(
        false,
        ">= rational(1, 10)",
        "<= rational(1, 4)",
    );
    world
}

#[trace("FR-196-AC-28", "FR-204-AC-45")]
#[test]
fn general_known_map_retains_native_bytes_and_duplicate_state() {
    let world = known_intern_world();
    run_indexed(
        "general_known_map_retains_native_bytes_and_duplicate_state",
        &[(0, &world, "Lower", true)],
    );
}

#[trace("FR-196-AC-13", "FR-204-AC-45")]
#[test]
fn general_owned_instance_copy_keeps_exact_fields_spent_prefix_and_first_stops() {
    let world = known_intern_world();
    run_indexed(
        "general_owned_instance_copy_keeps_exact_fields_spent_prefix_and_first_stops",
        &[(0, &world, "Lower", true)],
    );
}

#[trace("FR-196-AC-30", "FR-204-AC-45")]
#[test]
fn general_owned_post_key_moves_the_native_key_and_admits_box_after_field_copies() {
    let world = known_intern_world();
    run_indexed(
        "general_owned_post_key_moves_the_native_key_and_admits_box_after_field_copies",
        &[(0, &world, "Lower", true)],
    );
}

#[trace("FR-204-AC-45")]
#[test]
fn general_known_key_copy_preserves_input_octets_and_original_first_stops() {
    let world = known_intern_world();
    run_indexed(
        "general_known_key_copy_preserves_input_octets_and_original_first_stops",
        &[(0, &world, "Lower", true)],
    );
}

#[trace("FR-204-AC-45")]
#[test]
fn general_known_map_admits_record_growth_before_insertion_and_retains_stops() {
    run(
        "general_known_map_admits_record_growth_before_insertion_and_retains_stops",
        &[],
    );
}

#[trace("FR-196-AC-29", "FR-196-AC-31", "FR-204-AC-43")]
#[test]
fn general_window_inventory_retains_partial_future_law_before_valid_given_zero() {
    let world = window_law_world(0);
    run_indexed(
        "general_window_inventory_retains_partial_future_law_before_valid_given_zero",
        &[(0, &world, "Lower", true)],
    );
}

#[trace("FR-187-AC-3", "FR-196-AC-31")]
#[test]
fn general_selected_given_positive_delay_keeps_zero_post_not_markov() {
    let world = window_law_world(1);
    run_indexed(
        "general_selected_given_positive_delay_keeps_zero_post_not_markov",
        &[(1, &world, "Lower", true)],
    );
}

#[trace("FR-204-AC-45")]
#[test]
fn general_window_and_current_laws_preserve_original_prefix_and_cancel_failures() {
    let worlds = [
        window_law_world(2),
        window_law_world(3),
        window_law_world(4),
        window_law_world(5),
    ];
    run_indexed(
        "general_window_and_current_laws_preserve_original_prefix_and_cancel_failures",
        &[
            (2, &worlds[0], "Lower", true),
            (3, &worlds[1], "Lower", true),
            (4, &worlds[2], "Lower", true),
            (5, &worlds[3], "Lower", true),
        ],
    );
}

#[trace("FR-196-AC-25", "FR-204-AC-45")]
#[test]
fn general_transition_copies_keep_two_positions_and_original_prefix_causes() {
    let worlds = [
        transition_world(),
        transition_world(),
        transition_world(),
        transition_world(),
    ];
    run_indexed(
        "general_transition_copies_keep_two_positions_and_original_prefix_causes",
        &[
            (0, &worlds[0], "Q", true),
            (1, &worlds[1], "Q", true),
            (2, &worlds[2], "Q", true),
            (3, &worlds[3], "Q", true),
        ],
    );
}

#[trace("FR-204-AC-45")]
#[test]
fn general_builder_capacity_owner_preserves_vector_and_queue_order_and_first_error() {
    run(
        "general_builder_capacity_owner_preserves_vector_and_queue_order_and_first_error",
        &[],
    );
}

#[trace("FR-204-AC-45")]
#[test]
fn general_builder_capacity_denies_spent_storage_work_and_cancellation_before_growth() {
    run(
        "general_builder_capacity_denies_spent_storage_work_and_cancellation_before_growth",
        &[],
    );
}

#[trace("FR-204-AC-45")]
#[test]
fn general_builder_capacity_growth_reserves_the_new_full_request_without_refund() {
    run(
        "general_builder_capacity_growth_reserves_the_new_full_request_without_refund",
        &[],
    );
}

#[trace("FR-196-AC-30", "FR-924-AC-10", "FSpec-FR-725-AC-16")]
#[test]
fn general_producer_source_observes_noop_clock_changes_and_qualified_idle() {
    let world = observation_world();
    run_indexed(
        "general_producer_source_observes_noop_clock_changes_and_qualified_idle",
        &[(0, &world, "Q", true)],
    );
}

#[trace("FR-204-AC-44", "FR-204-AC-45")]
#[test]
fn a_dead_corner_behind_a_mandatory_free_proposal_stops_the_producer() {
    let declarations = "\ntime invariant Bound when { true } { self.x <= 3 ms }\n";
    let refused = planner_world(
        &[("again", "self.x = 0 ms"), ("up", "self.x > 1 ms")],
        declarations,
    );
    let kept = planner_world(&[("up", "self.x > 1 ms")], declarations);
    run(
        "a_dead_corner_behind_a_mandatory_free_proposal_stops_the_producer",
        &[(&refused, "Q", true), (&kept, "Q", true)],
    );
}

#[trace("FR-196-AC-29", "FR-204-AC-45")]
#[test]
fn native_given_fire_keeps_the_strict_free_winner_at_a_shared_corner() {
    let world = planner_world(
        &[("a", "self.x > 0 ms and self.x < 1 ms"), ("g", "true")],
        "\ndelay M::Call::g ~ discrete { 1 ms: 1 };\n",
    );
    run_indexed(
        "native_given_fire_keeps_the_strict_free_winner_at_a_shared_corner",
        &[(0, &world, "Q", true)],
    );
}

#[trace("FR-196-AC-29")]
#[test]
fn general_free_planner_cannot_drop_a_loser_whose_window_expired() {
    let world = planner_world(
        &[("early", "self.x = 1 ms"), ("later", "self.x = 2 ms")],
        "",
    );
    run_indexed(
        "general_free_planner_cannot_drop_a_loser_whose_window_expired",
        &[(0, &world, "Q", true)],
    );
}

#[trace("FR-196-AC-25", "FR-196-AC-29")]
#[test]
fn general_free_planner_keeps_forced_ties_and_each_original_order() {
    let world = planner_world(&[("a", "self.x = 1 ms"), ("b", "self.x = 1 ms")], "");
    run_indexed(
        "general_free_planner_keeps_forced_ties_and_each_original_order",
        &[(0, &world, "Q", true)],
    );
}

#[trace("FR-196-AC-25", "FR-196-AC-29", "FR-204-AC-43", "FR-204-AC-45")]
#[test]
fn potential_native_laws_preserve_ordinary_rows_and_full_clock_selectors() {
    let world = clock_world(false);
    run_indexed(
        "potential_native_laws_preserve_ordinary_rows_and_full_clock_selectors",
        &[(0, &world, "Q", false)],
    );
}

#[trace("FR-187-AC-3", "FR-196-AC-25", "FR-204-AC-43")]
#[test]
fn potential_native_selected_zero_and_multiple_keep_original_stage_diagnostics() {
    let single = clock_world(false);
    let multiple = clock_world(true);
    run_indexed(
        "potential_native_selected_zero_and_multiple_keep_original_stage_diagnostics",
        &[(1, &single, "Q", false), (2, &multiple, "Q", false)],
    );
}

#[trace("FR-187-AC-3", "FR-204-AC-20")]
#[test]
fn potential_native_weights_precede_selected_pm3_and_real_disabling_post() {
    let world = mixed_world();
    run_indexed(
        "potential_native_weights_precede_selected_pm3_and_real_disabling_post",
        &[(3, &world, "Q", false)],
    );
}

#[trace("FR-187-AC-3", "FSpec-FR-725-AC-16")]
#[test]
fn potential_native_effect_comparator_retains_clock_and_unknown_distinctions() {
    let world = effect_world();
    run_indexed(
        "potential_native_effect_comparator_retains_clock_and_unknown_distinctions",
        &[(4, &world, "Q", false)],
    );
}

#[trace("FR-204-AC-45")]
#[test]
fn potential_native_query_preserves_original_spent_prefix_and_first_stop() {
    let worlds = [
        clock_world(false),
        clock_world(false),
        clock_world(false),
        clock_world(false),
    ];
    run_indexed(
        "potential_native_query_preserves_original_spent_prefix_and_first_stop",
        &[
            (5, &worlds[0], "Q", false),
            (6, &worlds[1], "Q", false),
            (7, &worlds[2], "Q", false),
            (8, &worlds[3], "Q", false),
        ],
    );
}

#[trace("FR-196-AC-25", "FR-196-AC-28", "FR-204-AC-45")]
#[test]
fn native_schedule_copy_preserves_full_opaque_selectors_and_encoded_document() {
    let world = clock_world(false);
    run_indexed(
        "native_schedule_copy_preserves_full_opaque_selectors_and_encoded_document",
        &[(0, &world, "Q", false)],
    );
}

#[trace("FR-204-AC-45")]
#[test]
fn native_schedule_copy_exact_and_short_original_prefix_stop_without_partial_result() {
    let world = clock_world(false);
    run_indexed(
        "native_schedule_copy_exact_and_short_original_prefix_stop_without_partial_result",
        &[(0, &world, "Q", false)],
    );
}

#[trace("FR-204-AC-45")]
#[test]
fn native_schedule_copy_first_work_and_original_deadline_precede_storage() {
    let world = clock_world(false);
    run_indexed(
        "native_schedule_copy_first_work_and_original_deadline_precede_storage",
        &[(0, &world, "Q", false)],
    );
}

#[trace("FR-196-AC-28", "FR-196-AC-31", "FR-204-AC-45")]
#[test]
fn native_copy_family_retains_full_given_fire_and_remaining_histories() {
    let world = copy_history_world();
    run_indexed(
        "native_copy_family_retains_full_given_fire_and_remaining_histories",
        &[(0, &world, "Upper", true)],
    );
}

#[trace("FR-196-AC-30", "FR-204-AC-45")]
#[test]
fn edge_index_set_orders_deduplicates_and_queries_through_original_admission() {
    run(
        "edge_index_set_orders_deduplicates_and_queries_through_original_admission",
        &[],
    );
}

#[trace("FR-196-AC-30", "FR-204-AC-45")]
#[test]
fn edge_index_set_growth_denies_before_mutation_without_refunding_prefix() {
    run(
        "edge_index_set_growth_denies_before_mutation_without_refunding_prefix",
        &[],
    );
}

#[trace("FR-196-AC-30", "FR-204-AC-45")]
#[test]
fn edge_index_set_preserves_concrete_owner_first_work_storage_and_deadline_causes() {
    run(
        "edge_index_set_preserves_concrete_owner_first_work_storage_and_deadline_causes",
        &[],
    );
}

fn continuation_world(reset: bool) -> crate::timed_world::World {
    crate::timed_world::world(
            &crate::timed_world::document(&["x"], &[("pulse", if reset { &["x"][..] } else { &[][..] })]),
            "profile inf = \"filament.temporal.infinite-trace/v1\";\n",
            &format!("{}\n\
                pre Pulse using v on M::Call::pulse {{ self.x > 0 ms }}\n\
                post Pulsed using v on M::Call::pulse {{ {} }}\n\
                time invariant Bounded when {{ true }} {{ self.x < 1 ms }}\n\
                probabilistic Q using inf on M over (c: M::Call) under every scheduler on origin {{\
                long_run_fraction holds(c.x <= rational(1,2) ms) weighted by delay >= rational(1,2) }}\n",
                crate::timed_world::DENSE, if reset { "self.x = 0 ms" } else { "true" }),
        )
}

fn continuation_bounded_world(first: &str, second: &str) -> crate::timed_world::World {
    crate::timed_world::world(
            &crate::timed_world::document(&["x"], &[]),
            "profile inf = \"filament.temporal.infinite-trace/v1\";\n",
            &format!("{}\n\
                time invariant First when {{ true }} {{ self.x {first} 3 ms }}\n\
                time invariant Second when {{ true }} {{ self.x {second} 5 ms }}\n\
                probabilistic Q using inf on M over (c: M::Call) under every scheduler on origin {{\
                long_run_fraction holds(c.x <= rational(1,2) ms) weighted by delay >= rational(1,2) }}\n",
                crate::timed_world::DENSE),
        )
}

fn continuation_clocks_world(second: &str) -> crate::timed_world::World {
    let world = crate::timed_world::world(
                &crate::timed_world::document(&["x", "y"], &[]),
                "profile inf = \"filament.temporal.infinite-trace/v1\";\n",
                &format!("{}\n\
                    time invariant First when {{ true }} {{ self.x <= 5 ms }}\n\
                    time invariant Second when {{ true }} {{ self.y {second} 1 ms }}\n\
                    probabilistic Q using inf on M over (c: M::Call) under every scheduler on origin {{\
                    long_run_fraction holds(c.x <= rational(1,2) ms) weighted by delay >= rational(1,2) }}\n",
                    crate::timed_world::DENSE),
            );
    world
}

fn continuation_retry_world() -> crate::timed_world::World {
    let mut package: serde_json::Value = serde_json::from_slice(&crate::timed_world::document(
        &["x"],
        &[("retry", &["phase", "x"])],
    ))
    .unwrap();
    package["types"][1]["operations"][0]["params"] = serde_json::json!([{
        "identity": crate::timed_world::ident("Call/retry/again"),
        "name": "again", "typeRef": "ix://filament/native/Boolean", "presence": "required", "nullable": false,
        "defaultKind": "none", "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
        "origin": {"source": {"sourceIdentity": crate::timed_world::ident("spec"), "path": "spec.fspec",
            "startLine": 1, "startColumn": 1}},
    }]);
    let world = crate::timed_world::world(&serde_json::to_vec(&package).unwrap(),
            "profile inf = \"filament.temporal.infinite-trace/v1\";\n",
            &format!("{}\n\
                pre Retry using v on M::Call::retry {{ self.phase = 0 and self.x >= 1 ms }}\n\
                post Retried using v on M::Call::retry {{\
                    ((again and self.phase = 0) or (not again and self.phase = 1)) and self.x = 0 ms }}\n\
                random M::Call::retry(again) ~ {{ true: 1, false: 1 }};\n\
                time invariant RetryBound when {{ self.phase = 0 }} {{ self.x <= 1 ms }}\n\
                time invariant Locked when {{ self.phase = 1 }} {{ self.x <= 0 ms }}\n\
                probabilistic Q using inf on M over (c: M::Call) under every scheduler on origin {{\
                    long_run_fraction holds(c.phase = 0) weighted by delay <= rational(1,2) }}\n",
                crate::timed_world::DENSE));
    world
}

fn workload_suppressed_world() -> crate::timed_world::World {
    let world = crate::timed_world::world_with_mode(
            &crate::timed_world::document(&["x"], &[("a", &["phase"]), ("b", &["phase"])]),
            "profile inf = \"filament.temporal.infinite-trace/v1\";\n\
             profile d = \"filament.value.integer-division.truncating/v1\";\n",
            &format!("{}\n\
                function quotient using v(divisor: Integer): Integer pure {{ 1 div divisor }}\n\
                pre A using v on M::Call::a {{ self.phase = 0 }}\n\
                post APost using v on M::Call::a {{ self.phase = 1 }}\n\
                pre B using v on M::Call::b {{ self.phase = 0 }}\n\
                post BPost using v on M::Call::b {{ self.phase = 2 }}\n\
                delay M::Call::a ~ discrete {{ 1 ms: 1 }};\n\
                delay M::Call::b ~ discrete {{ 1 ms: 1 }};\n\
                workload W on M {{ weight Call::a = 1; weight Call::b = 0; }}\n\
                probabilistic Q using inf on M over (c: M::Call) under W on origin {{\
                long_run_fraction holds(quotient(2 - c.phase) >= 0) weighted by delay >= rational(1,2) }}",
                crate::timed_world::DENSE),
            filament_semantic_value::checking::CheckMode::Kernel,
        );
    world
}

#[trace("FR-204-AC-44", "FR-204-AC-45", "FR-877-AC-17")]
#[test]
fn general_actual_ready_bounded_positive_zeno_source_gets_only_original_ready_lock_facts() {
    let world = continuation_world(false);
    run_indexed(
        "general_actual_ready_bounded_positive_zeno_source_gets_only_original_ready_lock_facts",
        &[(0, &world, "Q", true)],
    );
}

#[trace("FR-204-AC-44")]
#[test]
fn a_persistent_lock_needs_its_tightest_bound_attained() {
    let worlds = [
        continuation_bounded_world("<", "<="),
        continuation_bounded_world("<=", "<"),
        continuation_bounded_world("<=", "<="),
    ];
    run(
        "a_persistent_lock_needs_its_tightest_bound_attained",
        &[
            (&worlds[0], "Q", true),
            (&worlds[1], "Q", true),
            (&worlds[2], "Q", true),
        ],
    );
}

#[trace("FR-204-AC-44")]
#[test]
fn a_persistent_lock_needs_every_clocks_tightest_bound_attained() {
    let first = continuation_clocks_world("<");
    let second = continuation_clocks_world("<=");
    run(
        "a_persistent_lock_needs_every_clocks_tightest_bound_attained",
        &[(&first, "Q", true), (&second, "Q", true)],
    );
}

#[trace("FR-204-AC-44", "FR-204-AC-45", "FR-877-AC-17")]
#[test]
fn general_actual_ready_source_with_positive_reset_divergence_is_not_a_lock() {
    let world = continuation_world(true);
    run_indexed(
        "general_actual_ready_source_with_positive_reset_divergence_is_not_a_lock",
        &[(0, &world, "Q", true)],
    );
}

#[trace("FR-204-AC-44", "FR-204-AC-45", "FR-877-AC-17")]
#[test]
fn general_ready_retry_keeps_its_probability_zero_divergent_continuation() {
    let world = continuation_retry_world();
    run_indexed(
        "general_ready_retry_keeps_its_probability_zero_divergent_continuation",
        &[(0, &world, "Q", true)],
    );
}

#[trace("FR-204-AC-44", "FR-204-AC-45")]
#[test]
fn general_ready_source_qualification_keeps_original_spent_storage_and_late_cancel() {
    let worlds = [
        continuation_world(false),
        continuation_world(false),
        continuation_world(false),
    ];
    run(
        "general_ready_source_qualification_keeps_original_spent_storage_and_late_cancel",
        &[
            (&worlds[0], "Q", true),
            (&worlds[1], "Q", true),
            (&worlds[2], "Q", true),
        ],
    );
}

#[trace("FR-204-AC-44", "FR-204-AC-45")]
#[test]
fn general_persistent_masks_keep_spent_storage_and_first_work_or_deadline() {
    let worlds = [
        continuation_world(false),
        continuation_world(false),
        continuation_world(false),
    ];
    run(
        "general_persistent_masks_keep_spent_storage_and_first_work_or_deadline",
        &[
            (&worlds[0], "Q", true),
            (&worlds[1], "Q", true),
            (&worlds[2], "Q", true),
        ],
    );
}

#[trace("FR-204-AC-44", "FR-204-AC-45")]
#[test]
fn general_persistent_mask_exact_request_stays_spent_before_the_next_mask() {
    let world = continuation_world(false);
    run_indexed(
        "general_persistent_mask_exact_request_stays_spent_before_the_next_mask",
        &[(0, &world, "Q", true)],
    );
}

#[trace("FR-204-AC-44", "FR-204-AC-45", "FR-877-AC-17")]
#[test]
fn general_persistent_result_retention_keeps_native_suffixes_without_duplicate_locks() {
    let world = continuation_world(false);
    run_indexed(
        "general_persistent_result_retention_keeps_native_suffixes_without_duplicate_locks",
        &[(0, &world, "Q", true)],
    );
}

#[trace("FR-204-AC-45")]
#[test]
fn general_native_lock_result_capacity_fits_then_refuses_growth_before_mutation() {
    let world = continuation_world(false);
    run_indexed(
        "general_native_lock_result_capacity_fits_then_refuses_growth_before_mutation",
        &[(0, &world, "Q", true)],
    );
}

#[trace("FR-196-AC-29", "FR-196-AC-31", "FR-204-AC-45")]
#[test]
fn general_planner_buffers_keep_native_ready_cache_due_and_payloads() {
    let world = crate::timed_world::general_original_share_world(
        false,
        ">= rational(1,4)",
        "<= rational(3,4)",
    );
    run_indexed(
        "general_planner_buffers_keep_native_ready_cache_due_and_payloads",
        &[(0, &world, "Lower", true)],
    );
}

#[trace("FR-204-AC-45")]
#[test]
fn general_planner_scalar_copy_keeps_exact_prefix_short_work_and_deadline() {
    let world = crate::timed_world::general_original_share_world(
        false,
        ">= rational(1,4)",
        "<= rational(3,4)",
    );
    run_indexed(
        "general_planner_scalar_copy_keeps_exact_prefix_short_work_and_deadline",
        &[(0, &world, "Lower", true)],
    );
}

#[trace("FR-204-AC-45")]
#[test]
fn general_distinct_byte_storage_copies_native_duplicates_then_stops_growth() {
    let world = crate::timed_world::general_original_share_world(
        false,
        ">= rational(1,4)",
        "<= rational(3,4)",
    );
    run_indexed(
        "general_distinct_byte_storage_copies_native_duplicates_then_stops_growth",
        &[(0, &world, "Lower", true)],
    );
}

#[trace("FR-204-AC-45")]
#[test]
fn general_planner_queue_admits_descriptor_and_moves_complete_native_position() {
    let world = crate::timed_world::general_original_share_world(
        false,
        ">= rational(1,4)",
        "<= rational(3,4)",
    );
    run_indexed(
        "general_planner_queue_admits_descriptor_and_moves_complete_native_position",
        &[(0, &world, "Lower", true)],
    );
}

#[trace("FR-204-AC-20", "FR-921-AC-33", "FSpec-FR-725-AC-20")]
#[test]
fn native_workload_ties_keep_original_ready_shares_and_one_automatic_row() {
    let world = crate::timed_world::general_original_share_world(
        false,
        ">= rational(1, 10)",
        "<= rational(1, 4)",
    );
    run_indexed(
        "native_workload_ties_keep_original_ready_shares_and_one_automatic_row",
        &[(0, &world, "Lower", true)],
    );
}

#[trace("FR-921-AC-33", "FSpec-FR-725-AC-13")]
#[test]
fn native_workload_point_proposals_and_open_free_choices_have_distinct_objectives() {
    let points = crate::timed_world::general_free_share_world(
        false,
        ">= rational(1, 10)",
        "<= rational(3, 4)",
    );
    let open = crate::timed_world::general_free_share_world(
        true,
        ">= rational(1, 10)",
        "<= rational(3, 4)",
    );
    run(
        "native_workload_point_proposals_and_open_free_choices_have_distinct_objectives",
        &[(&points, "Lower", true), (&open, "Lower", true)],
    );
}

#[trace("FR-204-AC-20", "FR-204-AC-21", "FSpec-FR-725-AC-20")]
#[test]
fn a_suppressed_zero_due_never_stages_its_undefined_post_before_the_positive_disabler() {
    let world = workload_suppressed_world();
    run_indexed(
        "a_suppressed_zero_due_never_stages_its_undefined_post_before_the_positive_disabler",
        &[(0, &world, "Q", true)],
    );
}

#[trace("FR-204-AC-20", "FR-921-AC-33", "FSpec-FR-725-AC-20")]
#[test]
fn native_zero_pm2_keeps_ready_counts_unit_parity_and_b_last_one_sixth() {
    let zero = crate::timed_world::ready_zero_share_world(false, false);
    let positive = crate::timed_world::ready_zero_share_world(true, false);
    run(
        "native_zero_pm2_keeps_ready_counts_unit_parity_and_b_last_one_sixth",
        &[
            (&zero, "ZeroLaw", false),
            (&zero, "UnitLaw", false),
            (&positive, "ZeroLaw", false),
            (&positive, "UnitLaw", false),
        ],
    );
}

#[trace("FR-204-AC-20", "FR-921-AC-33", "FSpec-FR-725-AC-20")]
#[test]
fn native_zero_pm2_tracks_positive_exhaustion_disable_and_reenable() {
    let world = crate::timed_world::ready_zero_share_world(false, true);
    run_indexed(
        "native_zero_pm2_tracks_positive_exhaustion_disable_and_reenable",
        &[(0, &world, "ZeroLaw", false)],
    );
}

#[trace("FR-204-AC-20", "FR-187-AC-3", "FR-196-AC-29")]
#[test]
fn original_given_workload_completion_suppresses_mixed_zero_before_native_disabling_post() {
    let world = mixed_world_for(
        "Quiet",
        "delay M::Call::a ~ discrete { 1 ms: 1 };\n\
             delay M::Call::b ~ discrete { 1 ms: 1 };\n\
             delay M::Call::c ~ discrete { 1 ms: 1 };\n",
    );
    run_indexed(
        "original_given_workload_completion_suppresses_mixed_zero_before_native_disabling_post",
        &[(0, &world, "Q", false)],
    );
}

#[trace("FR-204-AC-20", "FR-187-AC-3", "FR-196-AC-29")]
#[test]
fn original_given_workload_completion_keeps_a_positive_mixed_draw_refusal() {
    let world = mixed_world_for(
        "W",
        "delay M::Call::a ~ discrete { 1 ms: 1 };\n\
             delay M::Call::b ~ discrete { 1 ms: 1 };\n\
             delay M::Call::c ~ discrete { 1 ms: 1 };\n",
    );
    run_indexed(
        "original_given_workload_completion_keeps_a_positive_mixed_draw_refusal",
        &[(0, &world, "Q", false)],
    );
}

// Source-only handoff: original real fixture constructors moved to analyzer.
// Not source inclusion and not a runtime result. All cases use original Q,
// except free retention waiting case4 uses Lower. All return genuine reference c.

fn b23_native_fire_lock_world(index: usize) -> crate::timed_world::World {
    let (guard, bound) = [
        ("self.x = 0 ms", "0"),
        ("self.x = 1 ms", "1"),
        ("self.x > 0 ms and self.x < 1 ms", "1"),
    ][index];
    crate::timed_world::world(
        &crate::timed_world::document(&["x"], &[("a", &["x"])]),
        "profile inf = \"filament.temporal.infinite-trace/v1\";\n",
        &format!(
            "{}\n\
            pre A using v on M::Call::a {{ {guard} }}\n\
            post APost using v on M::Call::a {{ self.x = 0 ms }}\n\
            time invariant Bound when {{ true }} {{ self.x <= {bound} ms }}\n\
            probabilistic Q using inf on M over (c: M::Call) under every scheduler on origin {{\
            long_run_fraction holds(true) weighted by delay <= rational(1,2) }}\n",
            crate::timed_world::DENSE
        ),
    )
}

fn b23_infeasible_plan_world() -> crate::timed_world::World {
    crate::timed_world::world(
        &crate::timed_world::document(&["x"], &[("early", &[]), ("later", &[])]),
        "profile inf = \"filament.temporal.infinite-trace/v1\";\n",
        &format!(
            "{}\n\
            pre Early using v on M::Call::early {{ self.x = 1 ms }}\n\
            post EarlyPost using v on M::Call::early {{ true }}\n\
            pre Later using v on M::Call::later {{ self.x = 2 ms }}\n\
            post LaterPost using v on M::Call::later {{ true }}\n\
            time invariant Bound when {{ true }} {{ self.x <= 2 ms }}\n\
            probabilistic Q using inf on M over (c: M::Call) under every scheduler on origin {{\
            long_run_fraction holds(c.x <= 1 ms) weighted by delay <= rational(1,2) }}\n",
            crate::timed_world::DENSE
        ),
    )
}

// Ordered-mass case supplies indices0(max3,false),1(max2,false).
// All-ineligible case supplies index0(max2,true).
fn b23_eligible_given_world(maximum: u64, all_ineligible: bool) -> crate::timed_world::World {
    let delays = if all_ineligible {
        "3 ms: 3"
    } else {
        "3 ms: 3, 1 ms: 1, 2 ms: 2"
    };
    crate::timed_world::world(
        &crate::timed_world::document(&["x"], &[("a", &["phase"])]),
        "profile inf = \"filament.temporal.infinite-trace/v1\";\n",
        &format!("{}\n\
            pre A using v on M::Call::a {{ self.phase = 0 and self.x >= 1 ms and self.x <= {maximum} ms }}\n\
            post APost using v on M::Call::a {{ self.phase = 1 }}\n\
            time invariant Original when {{ self.phase = 0 }} {{ self.x <= {maximum} ms }}\n\
            delay M::Call::a ~ discrete {{ {delays} }};\n\
            probabilistic Q using inf on M over (c: M::Call) under every scheduler on origin {{\
            long_run_fraction holds(c.phase = 1) weighted by delay <= rational(1,2) }}\n",
            crate::timed_world::DENSE),
    )
}

// Free retention exercise0 success,1..3 firststops,4waiting queries;
// original helper is called with each case number, so use that fixture index.
fn b23_free_retention_world(index: usize) -> crate::timed_world::World {
    if index == 4 {
        crate::timed_world::general_workload_waiting_lock_with_branch_delay_world(
            0,
            ">= rational(3,4)",
            "<= rational(3,4)",
        )
    } else {
        crate::timed_world::world(
            &crate::timed_world::document(&["x"], &[("a", &["phase"])]),
            "profile inf = \"filament.temporal.infinite-trace/v1\";\n",
            &format!(
                "{}\n\
                pre A using v on M::Call::a {{ self.phase = 0 and self.x = 1 ms }}\n\
                post APost using v on M::Call::a {{ self.phase = 1 }}\n\
                time invariant Original when {{ self.phase = 0 }} {{ self.x <= 2 ms }}\n\
                time invariant Locked when {{ self.phase = 1 }} {{ self.x <= 1 ms }}\n\
                probabilistic Q using inf on M over (c: M::Call) under every scheduler on origin {{\
                long_run_fraction holds(c.x <= 1 ms) weighted by delay <= rational(1,2) }}\n",
                crate::timed_world::DENSE
            ),
        )
    }
}

#[trace(
    "FR-196-AC-28",
    "FR-196-AC-29",
    "FR-196-AC-30",
    "FR-204-AC-45",
    "FSpec-FR-725-AC-16"
)]
#[test]
fn free_retention_maps_real_expired_prefixes_and_moves_native_payloads() {
    let world = b23_free_retention_world(0);
    run(
        "free_retention_maps_real_expired_prefixes_and_moves_native_payloads",
        &[(&world, "Q", true)],
    );
}

#[trace("FR-204-AC-45")]
#[test]
fn free_retention_concrete_buffers_preserve_original_first_work_storage_and_deadline() {
    let worlds = [
        b23_free_retention_world(1),
        b23_free_retention_world(2),
        b23_free_retention_world(3),
    ];
    run_indexed(
        "free_retention_concrete_buffers_preserve_original_first_work_storage_and_deadline",
        &[
            (1, &worlds[0], "Q", true),
            (2, &worlds[1], "Q", true),
            (3, &worlds[2], "Q", true),
        ],
    );
}

#[trace(
    "FR-196-AC-15",
    "FR-196-AC-16",
    "FR-924-AC-10",
    "FR-204-AC-45",
    "FSpec-FR-725-AC-16"
)]
#[test]
fn edge_index_waiting_and_numeric_queries_use_their_original_callers() {
    let world = b23_free_retention_world(4);
    run_indexed(
        "edge_index_waiting_and_numeric_queries_use_their_original_callers",
        &[(4, &world, "Lower", true)],
    );
}

#[trace("FR-196-AC-31", "FR-204-AC-45")]
#[test]
fn native_given_scalar_map_orders_unsorted_support_and_conditions_original_mass() {
    let maximum_three = b23_eligible_given_world(3, false);
    let maximum_two = b23_eligible_given_world(2, false);
    run(
        "native_given_scalar_map_orders_unsorted_support_and_conditions_original_mass",
        &[(&maximum_three, "Q", true), (&maximum_two, "Q", true)],
    );
}

#[trace("FR-196-AC-31", "FR-204-AC-45")]
#[test]
fn all_ineligible_native_given_support_leaves_no_public_given_row() {
    let world = b23_eligible_given_world(2, true);
    run(
        "all_ineligible_native_given_support_leaves_no_public_given_row",
        &[(&world, "Q", true)],
    );
}

#[trace("FR-204-AC-10", "FR-204-AC-45")]
#[test]
fn general_native_proposal_relation_does_not_allocate_its_configured_scalar_ceiling() {
    run(
        "general_native_proposal_relation_does_not_allocate_its_configured_scalar_ceiling",
        &[],
    );
}

#[trace("FR-204-AC-45")]
#[test]
fn funded_lock_projection_exact_and_short_storage_keep_original_prefix_and_shape() {
    run(
        "funded_lock_projection_exact_and_short_storage_keep_original_prefix_and_shape",
        &[],
    );
}

#[trace("FR-204-AC-45")]
#[test]
fn funded_lock_projection_first_work_and_deadline_precede_storage() {
    run(
        "funded_lock_projection_first_work_and_deadline_precede_storage",
        &[],
    );
}

#[trace("FR-204-AC-45")]
#[test]
fn funded_lock_projection_initialization_and_partition_stops_keep_spent_storage() {
    run(
        "funded_lock_projection_initialization_and_partition_stops_keep_spent_storage",
        &[],
    );
}

#[trace("FR-204-AC-45")]
#[test]
fn original_partition_visit_preserves_late_deadline_and_spent_output() {
    run(
        "original_partition_visit_preserves_late_deadline_and_spent_output",
        &[],
    );
}

#[trace("FR-204-AC-44", "FR-204-AC-45")]
#[test]
fn native_fire_lock_scan_keeps_complete_commit_shape_and_exact_zero_test() {
    let worlds = [
        b23_native_fire_lock_world(0),
        b23_native_fire_lock_world(1),
        b23_native_fire_lock_world(2),
    ];
    run(
        "native_fire_lock_scan_keeps_complete_commit_shape_and_exact_zero_test",
        &[
            (&worlds[0], "Q", true),
            (&worlds[1], "Q", true),
            (&worlds[2], "Q", true),
        ],
    );
}

#[trace("FR-196-AC-29", "FR-204-AC-45")]
#[test]
fn native_infeasible_plan_uses_borrowed_inputs_and_keeps_real_copy_work_stops() {
    let world = b23_infeasible_plan_world();
    run(
        "native_infeasible_plan_uses_borrowed_inputs_and_keeps_real_copy_work_stops",
        &[(&world, "Q", true)],
    );
}
