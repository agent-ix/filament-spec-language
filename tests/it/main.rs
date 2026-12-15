// SPDX-License-Identifier: AGPL-3.0-or-later
//! The root crate's main integration-test binary (`it`); `request_binary.rs`
//! (`it_request`) and `handoff_binary.rs` (`it_handoff`) hold the rest, and
//! every integration test binary stays under 60,000 lines (NFR-145). Every
//! module below was
//! formerly its own `tests/<name>.rs` cargo test target, statically linking
//! the whole `filament-spec-language` crate plus its dependencies on its own
//! (measured, #306: 426 test executables across 109 targets took 106.6 GiB
//! in one worktree's target dir, against 2.7 GiB for every compiled
//! library). Each is now a `mod` of this one `it` target instead, so
//! `cargo test` pays one link step, not ~105 of them.
//!
//! Shared helpers live in `tests/support/` and are reached as
//! `crate::support::<name>` from any module below (see `tests/support/
//! mod.rs`). `tests/fixtures/` is unchanged.
//!
//! Modules that call `fsl-semantics`' test-only fixtures
//! (`DeclarationKey::fixture`, `ReaderAuthority::fixture` and friends) reach
//! them through this crate's `fsl-semantics` dev-dependency, which enables
//! that crate's `test-support` feature in every test build, so no
//! `mod` line here is feature-gated (the `checked-handoff` modules are the
//! `it_handoff` binary). The integration tests that exercise
//! only layer 3 live in `fsl-semantics/tests/it/`.
//!
//! No test here needs its own process. There is no `trybuild` compile-fail
//! test, no process-wide `std::env::set_var`/`remove_var`, and no `harness =
//! false` target under `tests/` (verified by grep across every file this
//! module absorbs); every test that spawns a subprocess does so through
//! `std::process::Command` with its own `.current_dir(...)`/args, which does
//! not touch this process's own state and is unaffected by running
//! alongside every other module here.

#[allow(
    dead_code,
    reason = "only some root binaries load a module that names it"
)]
const TEST_PACKAGE_NAME: &str = "root-integration-tests";

#[cfg(feature = "checked-handoff")]
#[allow(dead_code, reason = "package_run_route uses only the handoff helper")]
#[path = "../support/bare_equality_alias.rs"]
mod bare_equality;
#[allow(
    dead_code,
    unused_imports,
    reason = "each root binary uses the part of the shared helpers its modules need"
)]
mod command_harness;
#[allow(
    dead_code,
    unused_imports,
    reason = "each root binary uses the part of the shared helpers its modules need"
)]
pub(crate) mod examples;
pub(crate) mod negotiation;
#[allow(
    dead_code,
    unused_imports,
    reason = "each root binary uses the part of the shared helpers its modules need"
)]
#[path = "../support/package_inputs_helpers.rs"]
mod package_inputs_helpers;
#[allow(
    dead_code,
    unused_imports,
    reason = "each root binary uses the part of the shared helpers its modules need"
)]
#[path = "../../fsl-semantics/tests/support/reward_evaluator.rs"]
mod reward_evaluator;
#[path = "../support/mod.rs"]
pub(crate) mod support;

mod abstraction_relation_inert;
mod architecture_fixture_spine;
mod authoring_lifecycle;
mod checked_clause_kind_unique;
mod checked_package_state_core;
mod clock_reach;
mod complete_cst;
mod complete_editor;
mod config_version_spine;
mod diagnostic_golden;
mod dimension_node_v2;
mod dispatch_emission;
mod division_law_editor;
mod doc_snippets;
mod effect_boundary;
mod emit_readback_agreement;
mod error_producer_inputs;
mod evaluate_reads_no_display_strings;
mod evaluator_admission;
mod evaluator_corpus;
mod evaluator_differential;
mod evaluator_harness;
mod evaluator_provider_contract;
mod evidence_ledger_file;
mod exact_decimals;
mod extension_forms;
mod extension_s1_parse;
mod family_outcome_layering;
mod first_rule_readme;
mod formatter_identity;
mod forms_package_contracts;
mod forms_refusal_cause;
mod half_open_watermark;
mod hybrid_class_recursion;
mod layer_crate_reexports;
mod lifecycle_boundaries;
mod limit_name_patterns;
mod lowering_intake_boundaries;
mod modulo_claim_bounds;
mod name_resolution_confinement;
mod native_boundaries;
mod no_binary;
mod observation_model_header;
mod one_world_guard;
mod package_facade;
mod package_model_native;
mod package_run_route;
mod parse_operation;
mod port_role_identity;
mod producer_unit_identity;
mod record_sample_counterexample;
mod refinement_source_routes;
mod replay_library_clocks;
mod replay_multi_source;
mod replay_refinement_internals;
mod retained_criteria_matrix;
mod retired_mapped_extraction;
mod retired_native_runtime;
mod scale_and_runtime_measurements;
mod seam5_retired;
mod source_corpus;
mod spine_deletion_boundaries;
mod spine_retained_criteria;
mod standard_pin;
mod string_edge_marker;
mod temporal_negotiation;
mod temporal_selection_members;
mod temporal_uncertain_late;
mod temporal_v1_retired;
mod text_enum_identity;
mod timed_clock_unit;
mod union_nodes;
mod value_parity_profile_selections;
