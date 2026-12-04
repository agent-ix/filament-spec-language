---
id: TC-2704
title: "Provider-routing entries share one provider options type"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-964
    type: verifies
---
# TC-2704: Provider-routing entries share one provider options type

## Description

Verify that analyze and run take the run's FR-462 limits as `ProviderOptions.provider_limits`, that `Engine::external` holds no limits, and that `ProviderOptions.engine_set` selects the starting liveness registry. Scope: FR-964-AC-1 through FR-964-AC-4.

## Test Procedure

1. Call `analyze_with_providers` and `run_with_providers` with a recording provider and `deadline_ms` 250, `max_frame_bytes` 1048576; then with `ProviderOptions::default()`.
2. Register two recording providers in one run.
3. Call `analyze_with_providers` over an infinite-trace item with `EngineSet::Empty` and no provider, then with `EngineSet::Linked`.
4. Call `analyze_with_providers` for the same item with `EngineSet::Empty`, supplying EN-1 once and then twice.

Test: `fsl-command/tests/it/run_requirement_items.rs` `run_with_providers_settles_the_call_s_items_after_negotiation`.

## Expected Results

- Step 1: `deadline_ms` 250 and the frame limit 1048576 with the other defaults; then `deadline_ms` 600000.
- Step 2: both requests carry the run's limits.
- Step 3: `Empty` settles the item `unsupported` naming `temporal-satisfaction`, exit 21; `Linked` settles it by EN-1.
- Step 4: EN-1 alone fills the registry and settles the item. Two copies of EN-1 refuse `invalid-request` naming `providers`, exit 20.

Tests for steps 3 and 4: `fsl-command/tests/it/cli_contract/analyze.rs` (`the_linked_engine_set_settles_an_infinite_trace_item`, `the_empty_engine_set_settles_an_infinite_trace_item_unsupported`, `the_empty_engine_set_registers_a_supplied_liveness_engine`, and `the_empty_engine_set_refuses_duplicate_provider_ids`).
