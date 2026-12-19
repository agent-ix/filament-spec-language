// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original digital fixtures and names, with producer assertions kept below.

use super::*;

#[trace("FR-204-AC-45")]
#[test]
fn admitted_map_preserves_legacy_order_replacement_and_removal() {
    run(
        "admitted_map_preserves_legacy_order_replacement_and_removal",
        &[],
    );
}

#[trace("FR-204-AC-45")]
#[test]
fn map_and_queue_deny_original_spent_prefix_before_growth() {
    run(
        "map_and_queue_deny_original_spent_prefix_before_growth",
        &[],
    );
}

#[trace("FR-204-AC-45")]
#[test]
fn matched_map_cancellation_precedes_replacement_or_removal() {
    run(
        "matched_map_cancellation_precedes_replacement_or_removal",
        &[],
    );
}

#[trace("FR-204-AC-45")]
#[test]
fn direct_context_map_keeps_sorted_replacement_removal_and_payload_moves() {
    run(
        "direct_context_map_keeps_sorted_replacement_removal_and_payload_moves",
        &[],
    );
}

#[trace("FR-204-AC-45")]
#[test]
fn direct_context_map_exact_short_growth_and_storage_exhausted_removal_use_original_prefix() {
    run(
        "direct_context_map_exact_short_growth_and_storage_exhausted_removal_use_original_prefix",
        &[],
    );
}

#[trace("FR-204-AC-45")]
#[test]
fn direct_context_remove_retains_first_work_shift_and_zero_shift_deadline_stops() {
    run(
        "direct_context_remove_retains_first_work_shift_and_zero_shift_deadline_stops",
        &[],
    );
}

#[trace("FR-204-AC-45")]
#[test]
fn owned_map_consumption_moves_sorted_payloads_and_stops_at_original_callback_error() {
    run(
        "owned_map_consumption_moves_sorted_payloads_and_stops_at_original_callback_error",
        &[],
    );
}

#[trace("FR-196-AC-29")]
#[test]
fn general_actual_region_typing_precedes_endpoint_closure() {
    run(
        "general_actual_region_typing_precedes_endpoint_closure",
        &[],
    );
}

#[trace("FR-196-AC-29", "FR-204-AC-45")]
#[test]
fn general_actual_region_retains_the_callers_prior_storage_charge() {
    run(
        "general_actual_region_retains_the_callers_prior_storage_charge",
        &[],
    );
}

#[trace("FR-196-AC-29")]
#[test]
fn general_law_closure_does_not_invent_a_simultaneous_guard() {
    run(
        "general_law_closure_does_not_invent_a_simultaneous_guard",
        &[],
    );
}

#[trace("FR-196-AC-29")]
#[test]
fn general_law_closure_keeps_a_strict_free_winner_when_rounding_merges_delays() {
    run(
        "general_law_closure_keeps_a_strict_free_winner_when_rounding_merges_delays",
        &[],
    );
}

#[trace("FR-196-AC-29", "FR-204-AC-45")]
#[test]
fn general_native_law_closure_copies_actual_bounds_from_the_original_prefix() {
    run(
        "general_native_law_closure_copies_actual_bounds_from_the_original_prefix",
        &[],
    );
}

#[trace("FR-204-AC-44", "FR-204-AC-45")]
#[test]
fn source_region_coarsening_orders_residues_before_native_fraction_classes() {
    run(
        "source_region_coarsening_orders_residues_before_native_fraction_classes",
        &[],
    );
}

#[trace("FR-204-AC-44", "FR-204-AC-45")]
#[test]
fn source_region_coarsening_refuses_an_old_saturated_interval_crossing_source_boundaries() {
    run(
        "source_region_coarsening_refuses_an_old_saturated_interval_crossing_source_boundaries",
        &[],
    );
}

#[trace("FR-204-AC-20", "FR-196-AC-13", "FR-202-AC-25")]
#[test]
fn dynamic_native_due_episode_keeps_original_denominators_and_b_last_one_sixth() {
    let ordinary = timed_world::ready_zero_share_world(false, false);
    let outside = timed_world::ready_zero_share_world(true, false);
    run(
        "dynamic_native_due_episode_keeps_original_denominators_and_b_last_one_sixth",
        &[
            (&ordinary, "ZeroLaw", false),
            (&ordinary, "UnitLaw", false),
            (&outside, "ZeroLaw", false),
            (&outside, "UnitLaw", false),
        ],
    );
}

#[trace("FR-204-AC-20", "FR-204-AC-21", "FR-196-AC-13")]
#[test]
fn dynamic_native_due_episode_rechecks_disable_reenable_before_each_positive_choice() {
    let world = timed_world::ready_zero_share_world(false, true);
    run(
        "dynamic_native_due_episode_rechecks_disable_reenable_before_each_positive_choice",
        &[(&world, "ZeroLaw", false)],
    );
}

fn source_prefix_world() -> World {
    timed_world::world(
        &timed_world::document(&["x"], &[("pulse", &["x"])]),
        "profile ev = \"filament.temporal.timed/v1\";\n",
        &format!(
            "{}\
            pre Pulse using v on M::Call::pulse {{ self.x >= 1 ms }}\n\
            post Pulsed using v on M::Call::pulse {{ self.x = 0 ms }}\n\
            time invariant Bounded when {{ true }} {{ self.x <= 1 ms }}\n\
            probabilistic Q using ev on M over (c: M::Call) under every scheduler on origin {{ \
            quantile rational(1,2) of (elapsed from holds(c.inflight) until holds(c.late) within 4 ms) >= 1 ms }}",
            timed_world::DENSE,
        ),
    )
}

#[trace("FR-204-AC-45", "FR-877-AC-10")]
#[test]
fn source_valuation_denies_original_storage_scalar_work_and_cancel_prefixes() {
    let worlds = (0..4).map(|_| source_prefix_world()).collect::<Vec<_>>();
    let fixtures = worlds
        .iter()
        .map(|world| (world, "Q", false))
        .collect::<Vec<_>>();
    run(
        "source_valuation_denies_original_storage_scalar_work_and_cancel_prefixes",
        &fixtures,
    );
}

#[trace("FR-204-AC-45", "FR-877-AC-12")]
#[test]
fn admitted_source_valuation_and_grid_conversion_keep_legacy_exact_values() {
    let world = source_prefix_world();
    run(
        "admitted_source_valuation_and_grid_conversion_keep_legacy_exact_values",
        &[(&world, "Q", false)],
    );
}

#[trace("FR-196-AC-28", "FR-204-AC-45")]
#[test]
fn source_scheduled_identity_copy_denies_the_original_retained_prefix() {
    let world = source_prefix_world();
    run(
        "source_scheduled_identity_copy_denies_the_original_retained_prefix",
        &[(&world, "Q", false)],
    );
}

#[trace("FR-204-AC-45", "FR-877-AC-10")]
#[test]
fn source_clock_comparison_preserves_the_original_intermediate_integer_ceiling() {
    let world = source_prefix_world();
    run(
        "source_clock_comparison_preserves_the_original_intermediate_integer_ceiling",
        &[(&world, "Q", false)],
    );
}

#[trace("FR-204-AC-45")]
#[test]
fn source_capacity_growth_uses_original_prefix_before_changing_the_buffer() {
    let worlds = (0..3).map(|_| source_prefix_world()).collect::<Vec<_>>();
    let fixtures = worlds
        .iter()
        .map(|world| (world, "Q", false))
        .collect::<Vec<_>>();
    run(
        "source_capacity_growth_uses_original_prefix_before_changing_the_buffer",
        &fixtures,
    );
}

#[trace("FR-204-AC-45")]
#[test]
fn source_capacity_growth_remains_geometric_and_preserves_legacy_none() {
    let world = source_prefix_world();
    run(
        "source_capacity_growth_remains_geometric_and_preserves_legacy_none",
        &[(&world, "Q", false)],
    );
}

#[trace("FR-204-AC-45")]
#[test]
fn source_intern_denies_node_capacity_before_mutating_the_index_or_queue() {
    let world = source_prefix_world();
    run(
        "source_intern_denies_node_capacity_before_mutating_the_index_or_queue",
        &[(&world, "Q", false)],
    );
}

#[trace("FR-877-AC-10")]
#[test]
fn builder_visits_stop_at_the_item_bound_exact_fit_and_one_over() {
    let world = source_prefix_world();
    run(
        "builder_visits_stop_at_the_item_bound_exact_fit_and_one_over",
        &[(&world, "Q", false)],
    );
}

fn observer_world(activation: &str, predicate: &str) -> crate::timed_world::World {
    observer_world_with_post(activation, predicate, "self.phase = 1 and self.late = true")
}

fn observer_world_with_post(
    activation: &str,
    predicate: &str,
    post: &str,
) -> crate::timed_world::World {
    crate::timed_world::world(
        &crate::timed_world::document(&["x"], &[("arm", &["phase", "late"])]),
        "profile inf = \"filament.temporal.infinite-trace/v1\";\n",
        &format!(
            "{}\n\
            pre Arm using v on M::Call::arm {{ self.phase = 0 }}\n\
            post Armed using v on M::Call::arm {{ {post} }}\n\
            probabilistic Q using inf on M over (c: M::Call) under every scheduler {activation} {{ \
            long_run_fraction holds({predicate}) weighted by delay >= rational(1,2) }}",
            crate::timed_world::DENSE
        ),
    )
}

#[trace("FR-196-AC-30")]
#[test]
fn silent_delay_holds_truth_and_actual_idle_observation_reads_the_advanced_clock() {
    let world = observer_world("on origin", "c.x >= 1 ms");
    run(
        "silent_delay_holds_truth_and_actual_idle_observation_reads_the_advanced_clock",
        &[(&world, "Q", false)],
    );
}

#[trace("FR-875-AC-9", "FR-875-AC-10")]
#[test]
fn initial_each_first_undefined_preserves_guard_before_target_and_native_phase() {
    let worlds = ["quotient(q.phase) > 0", "true"].map(|guard| {
        let profiles = format!(
            "{}profile d = \"filament.value.integer-division.truncating/v1\";\n",
            crate::timed_hand_models::PROFILES,
        );
        let body = format!(
            "{}\n\
            function quotient using v(divisor: Integer): Integer pure {{ 2 div divisor }}\n\
            pre Arm using v on M::Call::arm {{ self.phase = 0 }}\n\
            post Armed using v on M::Call::arm {{ self.phase = 1 and self.late = true }}\n\
            probabilistic Q using inf on M over (c: M::Call) under every scheduler on each (q: M::Call) when ({guard}) {{ \
            long_run_fraction holds(quotient(q.phase) > 0) weighted by delay >= rational(1,2) }}",
            crate::timed_world::DENSE,
        );
        let world = crate::timed_world::world_with_mode(
            &crate::timed_world::document(&["x"], &[("arm", &["phase", "late"])]),
            &profiles,
            &body,
            filament_semantic_value::checking::CheckMode::Kernel,
        );
            world
    });
    let fixtures = worlds
        .iter()
        .map(|world| (world, "Q", false))
        .collect::<Vec<_>>();
    run(
        "initial_each_first_undefined_preserves_guard_before_target_and_native_phase",
        &fixtures,
    );
}

#[trace("FR-875-AC-9", "FR-875-AC-10")]
#[test]
fn actual_each_post_keeps_activation_sticky_when_the_guard_later_becomes_undefined() {
    let profiles = format!(
        "{}profile d = \"filament.value.integer-division.truncating/v1\";\n",
        crate::timed_hand_models::PROFILES,
    );
    let body = format!(
        "{}\n\
        function quotient using v(divisor: Integer): Integer pure {{ 2 div divisor }}\n\
        pre Arm using v on M::Call::arm {{ self.phase = 0 }}\n\
        post Armed using v on M::Call::arm {{ self.phase = 1 and self.late = true }}\n\
        probabilistic Q using inf on M over (c: M::Call) under every scheduler on each (q: M::Call) when (quotient(1 - q.phase) > 0) {{ \
        long_run_fraction holds(q.late) weighted by delay >= rational(1,2) }}",
        crate::timed_world::DENSE,
    );
    let world = crate::timed_world::world_with_mode(
        &crate::timed_world::document(&["x"], &[("arm", &["phase", "late"])]),
        &profiles,
        &body,
        filament_semantic_value::checking::CheckMode::Kernel,
    );
    run(
        "actual_each_post_keeps_activation_sticky_when_the_guard_later_becomes_undefined",
        &[(&world, "Q", false)],
    );
}

#[trace("FR-875-AC-9", "FR-875-AC-10")]
#[test]
fn later_each_activation_precedes_the_first_undefined_target_at_the_actual_post() {
    let profiles = format!(
        "{}profile d = \"filament.value.integer-division.truncating/v1\";\n",
        crate::timed_hand_models::PROFILES,
    );
    let body = format!(
        "{}\n\
        function quotient using v(divisor: Integer): Integer pure {{ 2 div divisor }}\n\
        pre Arm using v on M::Call::arm {{ self.phase = 0 }}\n\
        post Armed using v on M::Call::arm {{ self.phase = 1 and self.late = true }}\n\
        probabilistic Q using inf on M over (c: M::Call) under every scheduler on each (q: M::Call) when (q.late) {{ \
        long_run_fraction holds(quotient(q.phase * (1 - q.phase)) > 0) weighted by delay >= rational(1,2) }}",
        crate::timed_world::DENSE,
    );
    let world = crate::timed_world::world_with_mode(
        &crate::timed_world::document(&["x"], &[("arm", &["phase", "late"])]),
        &profiles,
        &body,
        filament_semantic_value::checking::CheckMode::Kernel,
    );
    run(
        "later_each_activation_precedes_the_first_undefined_target_at_the_actual_post",
        &[(&world, "Q", false)],
    );
}

#[trace("FR-196-AC-25")]
#[test]
fn certificate_key_attaches_the_actual_native_pending_draw_even_when_the_draw_is_empty() {
    let world = observer_world("on origin", "c.late");
    run(
        "certificate_key_attaches_the_actual_native_pending_draw_even_when_the_draw_is_empty",
        &[(&world, "Q", false)],
    );
}

#[trace("FR-196-AC-25")]
#[test]
fn a_native_post_resolution_retains_its_actual_complete_drawn_invocation() {
    let world = observer_world_with_post(
        "on origin",
        "c.late",
        "(self.phase = 1 or self.phase = 2) and self.late = true",
    );
    run(
        "a_native_post_resolution_retains_its_actual_complete_drawn_invocation",
        &[(&world, "Q", false)],
    );
}

#[trace("FR-204-AC-21", "FR-196-AC-30")]
#[test]
fn a_legal_post_is_observed_before_its_later_undefined_kernel_is_expanded() {
    let world = crate::timed_world::world_with_mode(
        &crate::timed_world::document(&["x"], &[("a", &["phase"]), ("b", &[])]),
        "profile inf = \"filament.temporal.infinite-trace/v1\";\n\
         profile d = \"filament.value.integer-division.truncating/v1\";\n",
        &format!("{}\n\
            function quotient using v(divisor: Integer): Integer pure {{ 1 div divisor }}\n\
            pre A using v on M::Call::a {{ self.phase = 0 }}\n\
            post APost using v on M::Call::a {{ self.phase = 1 }}\n\
            pre B using v on M::Call::b {{ if self.phase = 0 then true else quotient(1 - self.phase) > 0 }}\n\
            probabilistic Q using inf on M over (c: M::Call) under every scheduler on origin {{\
            long_run_fraction holds(quotient(1 - c.phase) >= 0) weighted by delay >= rational(1,2) }}",
            crate::timed_world::DENSE),
        filament_semantic_value::checking::CheckMode::Kernel,
    );
    run(
        "a_legal_post_is_observed_before_its_later_undefined_kernel_is_expanded",
        &[(&world, "Q", false)],
    );
}

#[trace("FR-204-AC-21")]
#[test]
fn native_tied_continuation_reads_the_updated_window_residual_and_restores_the_fire_cache() {
    let world = crate::timed_world::world(
        &crate::timed_world::document(&["x"], &[("a", &["late"]), ("b", &["late"])]),
        "profile timed = \"filament.temporal.timed/v1\";\n",
        &format!("{}\n\
            post A using v on M::Call::a {{ self.late = true }}\n\
            post B using v on M::Call::b {{ self.late = false }}\n\
            probabilistic Q using timed on M over (c: M::Call) under every scheduler on origin {{ \
            probability >= rational(1,2) [ always[0 ms, 2 ms] eventually[1 ms, 1 ms] holds(c.late) ] }}", crate::timed_world::DENSE),
    );
    run(
        "native_tied_continuation_reads_the_updated_window_residual_and_restores_the_fire_cache",
        &[(&world, "Q", false)],
    );
}

fn undefined_policy_world(free: &[&str], stop: u64) -> crate::timed_world::World {
    undefined_policy_world_with_zero_window(free, stop, false)
}

fn undefined_policy_world_with_zero_window(
    free: &[&str],
    stop: u64,
    zero_window: bool,
) -> crate::timed_world::World {
    undefined_policy_world_with_delays(free, stop, zero_window, "")
}

fn undefined_policy_world_with_delays(
    free: &[&str],
    stop: u64,
    zero_window: bool,
    additional_delays: &str,
) -> crate::timed_world::World {
    let mut operations = vec![("a", &["phase"][..])];
    operations.extend(free.iter().map(|name| (*name, &["phase"][..])));
    let mut body = String::from(crate::timed_world::DENSE);
    body.push_str("function quotient using v(divisor: Integer): Integer pure { 1 div divisor }\n");
    for (name, _) in &operations {
        let clock_guard = if zero_window && *name != "a" {
            " and self.x <= 0 ms"
        } else {
            ""
        };
        body.push_str(&format!(
            "pre Pre_{name} using v on M::Call::{name} {{ self.phase < {stop}{clock_guard} }}\n\
             post Post_{name} using v on M::Call::{name} {{ self.phase = pre(self.phase) + 1 }}\n",
        ));
    }
    body.push_str(
        "time invariant Ready when { self.phase = 0 } { self.x <= 3 ms }\n\
        delay M::Call::a ~ discrete { 2 ms: 1, 3 ms: 1 };\n",
    );
    body.push_str(additional_delays);
    body.push_str("workload W on M { weight Call::a = 1;");
    for name in free {
        body.push_str(&format!("weight Call::{name} = 1;"));
    }
    body.push_str(&format!("}}\n\
        probabilistic Q using inf on M over (c: M::Call) under W on origin {{\
        long_run_fraction holds(quotient({stop} - c.phase) >= 0) weighted by delay <= rational(1,2) }}\n"));
    crate::timed_world::world_with_mode(
        &crate::timed_world::document(&["x"], &operations),
        "profile inf = \"filament.temporal.infinite-trace/v1\";\n\
         profile d = \"filament.value.integer-division.truncating/v1\";\n",
        &body,
        filament_semantic_value::checking::CheckMode::Kernel,
    )
}

#[trace("FR-204-AC-20", "FR-196-AC-29", "FR-202-AC-8")]
#[test]
fn complete_tick_policy_searches_every_positive_given_row_beyond_candidate_zero() {
    let world = crate::timed_world::mixed_due_draw_world_with(
        crate::timed_hand_models::PROFILES,
        false,
        3,
        "delay M::Call::c ~ discrete { 0 ms: 1, 1 ms: 1 };\n",
    );
    run(
        "complete_tick_policy_searches_every_positive_given_row_beyond_candidate_zero",
        &[(&world, "Law", false)],
    );
}

#[trace("FR-204-AC-45", "FR-877-AC-10", "FR-196-AC-29")]
#[test]
fn complete_tick_policy_preserves_typed_stop_before_trying_another_assignment() {
    let worlds = (0..2)
        .map(|_| {
            crate::timed_world::mixed_due_draw_world_with(
                crate::timed_hand_models::PROFILES,
                false,
                3,
                "delay M::Call::c ~ discrete { 0 ms: 1, 1 ms: 1 };\n",
            )
        })
        .collect::<Vec<_>>();
    run(
        "complete_tick_policy_preserves_typed_stop_before_trying_another_assignment",
        &[(&worlds[0], "Law", false), (&worlds[1], "Law", false)],
    );
}

#[trace("FR-202-AC-8", "FR-202-AC-25", "FR-204-AC-20", "FR-204-AC-21")]
#[test]
fn complete_tick_policy_merges_disjoint_given_rows_at_the_first_undefined_post() {
    let world = undefined_policy_world(&["b"], 1);
    run(
        "complete_tick_policy_merges_disjoint_given_rows_at_the_first_undefined_post",
        &[(&world, "Q", false)],
    );
}

#[trace("FR-202-AC-8", "FR-202-AC-25", "FR-204-AC-20", "FR-204-AC-21")]
#[test]
fn complete_tick_policy_conditions_each_visible_prefix_before_later_histories_diverge() {
    let world = undefined_policy_world(&["b", "c", "d"], 2);
    run(
        "complete_tick_policy_conditions_each_visible_prefix_before_later_histories_diverge",
        &[(&world, "Q", false)],
    );
}

#[trace("FR-204-AC-20", "FR-196-AC-29", "FR-187-AC-3", "FR-202-AC-8")]
#[test]
fn complete_tick_policy_refuses_an_unobserved_positive_given_row_without_a_completion() {
    let world = crate::timed_world::mixed_due_draw_world_with(
        crate::timed_hand_models::PROFILES,
        false,
        2,
        "delay M::Call::c ~ discrete { 0 ms: 1, 1 ms: 1 };\n",
    );
    run(
        "complete_tick_policy_refuses_an_unobserved_positive_given_row_without_a_completion",
        &[(&world, "Law", false)],
    );
}

#[trace(
    "FR-202-AC-8",
    "FR-202-AC-25",
    "FR-196-AC-13",
    "FR-204-AC-20",
    "FR-204-AC-21"
)]
#[test]
fn complete_tick_policy_retains_merged_factors_in_a_completed_parent_episode() {
    let world = undefined_policy_world_with_zero_window(&["b"], 2, true);
    run(
        "complete_tick_policy_retains_merged_factors_in_a_completed_parent_episode",
        &[(&world, "Q", false)],
    );
}

#[trace("FR-204-AC-20", "FR-204-AC-21", "FR-196-AC-13", "FR-202-AC-25")]
#[test]
fn automatic_given_histories_merge_without_manufacturing_a_free_delay_policy() {
    let worlds = [1, 2].map(|stop| {
        let world = undefined_policy_world_with_delays(
            &["b"],
            stop,
            false,
            "delay M::Call::b ~ discrete { 0 ms: 1 };\n",
        );
        world
    });
    let fixtures = worlds
        .iter()
        .map(|world| (world, "Q", false))
        .collect::<Vec<_>>();
    run(
        "automatic_given_histories_merge_without_manufacturing_a_free_delay_policy",
        &fixtures,
    );
}

#[trace("FR-204-AC-20", "FR-204-AC-21", "FR-196-AC-30", "FR-202-AC-25")]
#[test]
fn automatic_given_first_undefined_post_precedes_its_remaining_due_kernel() {
    let world = crate::timed_world::world_with_mode(
        &crate::timed_world::document(&["x"], &[("a", &["phase"]), ("b", &[])]),
        "profile inf = \"filament.temporal.infinite-trace/v1\";\n\
         profile d = \"filament.value.integer-division.truncating/v1\";\n",
        &format!("{}\n\
            function quotient using v(divisor: Integer): Integer pure {{ 1 div divisor }}\n\
            pre A using v on M::Call::a {{ self.phase = 0 }}\n\
            post APost using v on M::Call::a {{ self.phase = 1 }}\n\
            pre B using v on M::Call::b {{ if self.phase = 0 then true else quotient(1 - self.phase) > 0 }}\n\
            delay M::Call::a ~ discrete {{ 0 ms: 1 }};\n\
            delay M::Call::b ~ discrete {{ 0 ms: 1 }};\n\
            workload W on M {{ weight Call::a = 1; weight Call::b = 0; }}\n\
            probabilistic Q using inf on M over (c: M::Call) under W on origin {{\
            long_run_fraction holds(quotient(1 - c.phase) >= 0) weighted by delay <= rational(1,2) }}",
            crate::timed_world::DENSE),
        filament_semantic_value::checking::CheckMode::Kernel,
    );
    run(
        "automatic_given_first_undefined_post_precedes_its_remaining_due_kernel",
        &[(&world, "Q", false)],
    );
}

#[trace("FR-204-AC-20", "FR-196-AC-13")]
#[test]
fn automatic_given_distribution_keeps_distinct_complete_physical_chains() {
    let world = crate::timed_world::ready_zero_share_world(false, true);
    run(
        "automatic_given_distribution_keeps_distinct_complete_physical_chains",
        &[(&world, "ZeroLaw", false)],
    );
}

fn source_graph_world() -> crate::timed_world::World {
    source_graph_world_with_given("")
}

fn source_graph_world_with_given(given: &str) -> crate::timed_world::World {
    crate::timed_world::world(
            &crate::timed_world::document(&["x"], &[("pulse", &["x"])]),
            "profile ev = \"filament.temporal.timed/v1\";\n",
            &format!("{}\n\
                pre Pulse using v on M::Call::pulse {{ self.x >= 1 ms }}\n\
                post Pulsed using v on M::Call::pulse {{ self.x = 0 ms }}\n\
                time invariant Bounded when {{ true }} {{ self.x <= 1 ms }}\n{given}\n\
                probabilistic Q using ev on M over (c: M::Call) under every scheduler on origin {{\
                quantile rational(1,2) of (elapsed from holds(c.inflight) until holds(c.late) within 4 ms) >= 1 ms }}\n",
                crate::timed_world::DENSE),
        )
}

#[trace("FR-204-AC-45", "FR-877-AC-10")]
#[test]
fn source_constructor_preserves_consumed_storage_before_graph_allocation() {
    let world = source_graph_world();
    run(
        "source_constructor_preserves_consumed_storage_before_graph_allocation",
        &[(&world, "Q", false)],
    );
}

#[trace("FR-204-AC-45", "FR-877-AC-10")]
#[test]
fn source_constructor_cannot_reset_spent_original_work() {
    let world = source_graph_world();
    run(
        "source_constructor_cannot_reset_spent_original_work",
        &[(&world, "Q", false)],
    );
}

#[trace("FR-204-AC-45")]
#[test]
fn source_constructor_retains_the_original_scalar_refusal_before_undecided_conversion() {
    let world = source_graph_world_with_given(
        "pre ScalarBudget using v on M::Call::pulse { self.phase + 8 > 0 }",
    );
    run(
        "source_constructor_retains_the_original_scalar_refusal_before_undecided_conversion",
        &[(&world, "Q", false)],
    );
}

#[trace("FR-204-AC-45", "FR-877-AC-10")]
#[test]
fn source_constructor_keeps_both_stricter_storage_ceilings() {
    let world = source_graph_world();
    run(
        "source_constructor_keeps_both_stricter_storage_ceilings",
        &[(&world, "Q", false)],
    );
}

#[trace("FR-204-AC-45", "FR-877-AC-10")]
#[test]
fn source_constructor_preserves_original_cancellation_before_allocation() {
    let world = source_graph_world();
    run(
        "source_constructor_preserves_original_cancellation_before_allocation",
        &[(&world, "Q", false)],
    );
}

#[trace("FR-877-AC-7", "FR-877-AC-10", "FR-204-AC-45")]
#[test]
fn source_constructor_refuses_unqualified_given_carry_and_clock_identity_shapes() {
    let given = source_graph_world_with_given("delay M::Call::pulse ~ discrete { 1 ms: 1 };");
    let timer = |n: &str| {
        json!({"record": {"type": crate::timed_world::ident("Timer"),
            "fields": {"n": {"integer": n}}}})
    };
    let collection = |written| {
        crate::timed_world::world_holding(
            &crate::timed_world::timers_document(2, &[("drop", if written { &["ts"][..] } else { &[][..] })]),
            "profile ev = \"filament.temporal.timed/v1\";\n",
            &format!("{}\npre DropGuard using v on M::Call::drop {{ true }}\n{}\n\
                probabilistic Q using ev on M over (c: M::Call) under every scheduler on origin {{\
                quantile rational(1,2) of (elapsed from holds(c.inflight) until holds(c.late) within 4 ms) >= 1 ms }}\n",
                crate::timed_world::DENSE,
                if written { "post DropFilter using v on M::Call::drop { self.ts = filter(e in pre(self.ts): e.n = 2) }" } else { "" }),
            &json!({"ts": {"sequence": [timer("1"), timer("2")]}}),
        )
    };
    let worlds = [given, collection(true), collection(false)];
    let fixtures = worlds
        .iter()
        .map(|world| (world, "Q", false))
        .collect::<Vec<_>>();
    run(
        "source_constructor_refuses_unqualified_given_carry_and_clock_identity_shapes",
        &fixtures,
    );
}

#[trace("FR-196-AC-6", "FR-877-AC-12", "FR-877-AC-17", "FR-204-AC-45")]
#[test]
fn admitted_source_constructor_preserves_actual_legacy_source_keys_and_divergence() {
    let world = source_graph_world();
    run(
        "admitted_source_constructor_preserves_actual_legacy_source_keys_and_divergence",
        &[(&world, "Q", false)],
    );
}

#[trace("FR-204-AC-35", "FR-877-AC-12", "FR-877-AC-17")]
#[test]
fn a_real_mixed_tie_keeps_due_dispatch_without_an_idle_summary() {
    let world = crate::timed_world::mixed_elapsed_race_world(
        "profile ev = \"filament.temporal.timed/v1\";\n",
        "probabilistic Refuted using ev on M over (c: M::Call) under every scheduler \
             on origin { quantile 0.75 of (elapsed from holds(c.inflight) until holds(c.late) \
             within 4 ms) <= 1 ms }\n",
        1,
    );
    run(
        "a_real_mixed_tie_keeps_due_dispatch_without_an_idle_summary",
        &[(&world, "Refuted", false)],
    );
}

#[trace("FR-877-AC-10", "FR-877-AC-12", "FR-877-AC-17")]
#[test]
fn a_fresh_native_source_lock_still_offers_its_idle_summary_without_pending_due() {
    let world = source_graph_world_with_given("delay M::Call::pulse ~ discrete { 2 ms: 1 };\n");
    run(
        "a_fresh_native_source_lock_still_offers_its_idle_summary_without_pending_due",
        &[(&world, "Q", false)],
    );
}

#[trace("FR-204-AC-45")]
#[test]
fn admitted_scc_and_backwards_preserve_exact_components_and_positive_paths() {
    run(
        "admitted_scc_and_backwards_preserve_exact_components_and_positive_paths",
        &[],
    );
}

#[trace("FR-204-AC-45")]
#[test]
fn restricted_walk_keeps_its_polls_charges_and_refusal_points() {
    run(
        "restricted_walk_keeps_its_polls_charges_and_refusal_points",
        &[],
    );
}

#[trace("FR-204-AC-45")]
#[test]
fn admitted_large_reverse_component_sorts_within_original_work_ceiling() {
    run(
        "admitted_large_reverse_component_sorts_within_original_work_ceiling",
        &[],
    );
}

#[trace("FR-204-AC-45")]
#[test]
fn admitted_traversal_retains_spent_storage_and_false_mask_cancellation() {
    run(
        "admitted_traversal_retains_spent_storage_and_false_mask_cancellation",
        &[],
    );
}

fn receipt_world() -> crate::timed_world::World {
    crate::timed_world::world_with_mode(
            &crate::timed_world::document(&["x"], &[("a", &["phase"]), ("b", &[])]),
            "profile inf = \"filament.temporal.infinite-trace/v1\";\n\
             profile d = \"filament.value.integer-division.truncating/v1\";\n",
            &format!(
                "{}\n\
                 function quotient using v(divisor: Integer): Integer pure {{ 1 div divisor }}\n\
                 pre A using v on M::Call::a {{ self.phase = 0 }}\n\
                 post APost using v on M::Call::a {{ self.phase = 1 }}\n\
                 pre B using v on M::Call::b {{ self.phase = 0 }}\n\
                 delay M::Call::a ~ discrete {{ 1 ms: 1 }};\n\
                 delay M::Call::b ~ discrete {{ 1 ms: 1 }};\n\
                 workload W on M {{ weight Call::a = 1; weight Call::b = 1; }}\n\
                 probabilistic Q using inf on M over (c: M::Call) under W on origin {{ \
                 long_run_fraction holds(quotient(1 - c.phase) >= 0) weighted by delay >= rational(1,2) }}",
                crate::timed_world::DENSE,
            ),
            filament_semantic_value::checking::CheckMode::Kernel,
        )
}

#[trace("FR-196-AC-14", "FR-196-AC-31", "FR-203-AC-33")]
#[test]
fn undefined_digital_mixed_receipt_names_every_positive_original_row_before_reading_the_post() {
    let world = crate::timed_world::world_with_mode(
            &crate::timed_world::document(&["x"], &[("a", &["phase"]), ("b", &[])]),
            "profile timed = \"filament.temporal.timed/v1\";\n\
             profile d = \"filament.value.integer-division.truncating/v1\";\n",
            &format!("{}\n\
                function quotient using v(divisor: Integer): Integer pure {{ 1 div divisor }}\n\
                pre A using v on M::Call::a {{ self.phase = 0 }}\n\
                post APost using v on M::Call::a {{ self.phase = 1 }}\n\
                pre B using v on M::Call::b {{ self.phase = 0 and self.x >= 1 ms and self.x <= 2 ms }}\n\
                delay M::Call::a ~ discrete {{ 1 ms: 1, 3 ms: 1 }};\n\
                workload W on M {{ weight Call::a = 1; weight Call::b = 1; }}\n\
                probabilistic Q using timed on M over (c: M::Call) under W on origin {{ \
                expected elapsed until holds(quotient(1 - c.phase) < 0) <= 4 ms }}", crate::timed_world::DENSE),
            filament_semantic_value::checking::CheckMode::Kernel,
        );
    run(
        "undefined_digital_mixed_receipt_names_every_positive_original_row_before_reading_the_post",
        &[(&world, "Q", false)],
    );
}

#[trace("FR-196-AC-8", "FR-196-AC-13", "FR-203-AC-33")]
#[test]
fn first_undefined_tied_post_keeps_due_key_and_automatic_choice_receipt() {
    let world = receipt_world();
    run(
        "first_undefined_tied_post_keeps_due_key_and_automatic_choice_receipt",
        &[(&world, "Q", false)],
    );
}

#[trace("FR-196-AC-13", "FR-196-AC-14", "FR-196-AC-28", "FR-204-AC-45")]
#[test]
fn original_trace_copy_keeps_context_full_policy_decision_source_and_nonempty_chain() {
    let world = receipt_world();
    run(
        "original_trace_copy_keeps_context_full_policy_decision_source_and_nonempty_chain",
        &[(&world, "Q", false)],
    );
}
