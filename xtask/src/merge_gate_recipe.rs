// SPDX-License-Identifier: AGPL-3.0-or-later
//! Path-based, name-filtered merge-gate recipes for FSL changes.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::{OsStr, OsString};
use std::fs;
use std::ops::ControlFlow;
use std::path::{Component, Path, PathBuf};
use std::process::Command;
use std::sync::{Arc, Mutex, PoisonError};
use std::time::Instant;

use ix_trace_rs::implements;

use crate::error::{Error, Result};

mod driver;
mod facade;
mod roots;

use roots::{ANALYZE_IT_ROOTS, COMMAND_IT_ROOTS, EVAL_IT_ROOTS, ROOT_IT_ROOTS, SEMANTICS_IT_ROOTS};

const LARGE_EMIT_FILTER: &str =
    "emit::tests::protocol_locations::a_function_body_100000_deep_projects_on_a_small_stack";
const LARGE_FAMILIES_FILTER: &str =
    "emit::tests::deep_bodies::explicit_limit::two_100000_step_families_measure_complete_wire_and_native_work";
const EMIT_SKIP: [&str; 2] = [
    "100000",
    "every_nested_form_emits_in_the_stratified_grammar_at_2_and_1000_levels",
];
const USAGE: &str = "usage: cargo xtask merge-gate-recipe --workspace <path> [--preflight] [--affected [--requirement-tests | --add-requirement-tests]] [--run --jobs N --owner <owner> --ticket <ticket> --class <class>] <changed-path>...";
const BUILD_INPUT_PATHS: &[&str] = &[
    "Cargo.toml",
    "Cargo.lock",
    "xtask/Cargo.toml",
    "xtask/build.rs",
    "xtask/src",
    ".cargo",
    "rust-toolchain.toml",
];
const REPOSITORY_STATIC_CHECKS: &[&str] = &[
    "cargo fmt --all -- --check",
    "cargo run --locked -p xtask -- string-edge",
    "cargo run --locked -p xtask -- canonical-types",
];

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum TestTarget {
    Library,
    Integration(String),
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct TestSelector {
    package: String,
    target: TestTarget,
    filter: Option<String>,
    exact: bool,
    skip: Vec<String>,
    timed: bool,
    threads: Option<usize>,
    no_match_is_note: bool,
    features: Vec<String>,
}

#[derive(Default)]
struct Recipe {
    selectors: BTreeSet<TestSelector>,
    notes: BTreeSet<String>,
}

#[derive(Debug)]
struct MainCheck {
    head: String,
    main: String,
    merge_base: String,
    overlaps: BTreeSet<String>,
}

#[derive(Clone, Copy)]
enum LibRule {
    SourceModule,
    Fixed(&'static str),
    NamedModules,
}

#[derive(Clone, Copy)]
enum ItRule {
    Fixed(&'static str),
    Exact(&'static str),
    LibraryExact(&'static str),
    ChangedModule,
    AllModules(&'static str),
}

#[derive(Clone, Copy)]
struct ItFilter {
    package: &'static str,
    rule: ItRule,
}

#[derive(Clone, Copy)]
struct LargeInput {
    package: &'static str,
    filter: &'static str,
    exact: bool,
}

#[derive(Clone, Copy)]
struct Rule {
    prefix: &'static str,
    package: Option<&'static str>,
    lib: Option<LibRule>,
    it_filters: &'static [ItFilter],
    large_input: &'static [LargeInput],
    note: Option<&'static str>,
    skips: &'static [&'static str],
    threads: Option<usize>,
}

const EMIT_CONSUMERS: &[ItFilter] = &[
    ItFilter {
        package: "fsl-analyze",
        rule: ItRule::Fixed("monitor_"),
    },
    ItFilter {
        package: "fsl-analyze",
        rule: ItRule::Fixed("timed_"),
    },
    ItFilter {
        package: "fsl-analyze",
        rule: ItRule::Fixed("hyper"),
    },
    ItFilter {
        package: "fsl-analyze",
        rule: ItRule::Fixed("probabilistic"),
    },
    ItFilter {
        package: "fsl-command",
        rule: ItRule::Fixed("run_requirement_items"),
    },
];
const PROBABILITY_CHECK_MODULES: ItFilter = ItFilter {
    package: "fsl-probability-check",
    rule: ItRule::AllModules("fsl-probability-check"),
};
const REPLAY_CONSUMERS: &[ItFilter] = &[
    ItFilter {
        package: "fsl-command",
        rule: ItRule::Fixed("dependency_handoff"),
    },
    ItFilter {
        package: "fsl-command",
        rule: ItRule::Fixed("run_requirement_items"),
    },
    ItFilter {
        package: "fsl-command",
        rule: ItRule::Fixed("run_text_witness"),
    },
    ItFilter {
        package: "fsl-analyze",
        rule: ItRule::Fixed("probabilistic_replay"),
    },
    ItFilter {
        package: "fsl-analyze",
        rule: ItRule::Fixed("bounded_probabilistic_replay"),
    },
    ItFilter {
        package: "fsl-analyze",
        rule: ItRule::Fixed("package_probabilistic"),
    },
];
/// Replay certificate and probability paths: the replay consumers plus every
/// `fsl-probability-check` module, which checks certificates through them.
const REPLAY_PROBABILITY_CONSUMERS: &[ItFilter] = &[
    PROBABILITY_CHECK_MODULES,
    ItFilter {
        package: "fsl-command",
        rule: ItRule::Fixed("dependency_handoff"),
    },
    ItFilter {
        package: "fsl-command",
        rule: ItRule::Fixed("run_requirement_items"),
    },
    ItFilter {
        package: "fsl-command",
        rule: ItRule::Fixed("run_text_witness"),
    },
    ItFilter {
        package: "fsl-analyze",
        rule: ItRule::Fixed("probabilistic_replay"),
    },
    ItFilter {
        package: "fsl-analyze",
        rule: ItRule::Fixed("bounded_probabilistic_replay"),
    },
    ItFilter {
        package: "fsl-analyze",
        rule: ItRule::Fixed("package_probabilistic"),
    },
];
/// Probabilistic front-end checks: the checker modules compile edited sources
/// through them.
const SEMANTICS_PROBABILITY_CONSUMERS: &[ItFilter] = &[
    PROBABILITY_CHECK_MODULES,
    ItFilter {
        package: "fsl-analyze",
        rule: ItRule::Fixed("timed_"),
    },
    ItFilter {
        package: "fsl-analyze",
        rule: ItRule::Fixed("timed_within_200"),
    },
    ItFilter {
        package: "fsl-analyze",
        rule: ItRule::Fixed("timed_within_201"),
    },
];
const INSPECT_CONSUMERS: &[ItFilter] = &[ItFilter {
    package: "fsl-command",
    rule: ItRule::Fixed("run_text_witness"),
}];
/// The engine filters every analyze source change runs, then the modules that
/// hold the source-route and package-route parity tests (FSL FR-940) for the
/// shared request settlement: `request.rs` and `analyze.rs` decide an item's
/// disposition for both routes. `document.rs` and `document/**` settle
/// both routes' documents and compositions; `analyze_composition_cli` holds
/// the composition parity tests (FR-1044-AC-10).
const ROUTE_PARITY_CONSUMERS: &[ItFilter] = &[
    ItFilter {
        package: "fsl-analyze",
        rule: ItRule::Fixed("monitor_"),
    },
    ItFilter {
        package: "fsl-analyze",
        rule: ItRule::Fixed("timed_"),
    },
    ItFilter {
        package: "fsl-analyze",
        rule: ItRule::Fixed("hyper"),
    },
    ItFilter {
        package: "fsl-analyze",
        rule: ItRule::Fixed("probabilistic"),
    },
    ItFilter {
        package: "fsl-analyze",
        rule: ItRule::Fixed("analyze_package_selection"),
    },
    ItFilter {
        package: "fsl-analyze",
        rule: ItRule::Fixed("analyze_request_wire"),
    },
    ItFilter {
        package: "fsl-analyze",
        rule: ItRule::Fixed("analyze_package_provider"),
    },
    ItFilter {
        package: "fsl-analyze",
        rule: ItRule::Fixed("analyze_composition_cli"),
    },
];
const EXACT_CONSUMERS: &[ItFilter] = &[
    PROBABILITY_CHECK_MODULES,
    ItFilter {
        package: "fsl-probability-check",
        rule: ItRule::Exact("certificate_kinds::value_bounds_certificates_are_accepted"),
    },
    ItFilter {
        package: "fsl-analyze",
        rule: ItRule::Fixed("probabilistic"),
    },
    ItFilter {
        package: "fsl-analyze",
        rule: ItRule::Fixed("timed_"),
    },
];
const COMMAND_PACKAGE_CONSUMERS: &[ItFilter] = &[
    ItFilter {
        package: "fsl-command",
        rule: ItRule::Fixed("package_run"),
    },
    ItFilter {
        package: "fsl-command",
        rule: ItRule::Fixed("run_requirement_items"),
    },
    ItFilter {
        package: "fsl-command",
        rule: ItRule::Fixed("dependency_handoff"),
    },
    ItFilter {
        package: "fsl-command",
        rule: ItRule::Fixed("run_text_witness"),
    },
];
const COMMAND_REQUIREMENT_CONSUMERS: &[ItFilter] = &[ItFilter {
    package: "fsl-command",
    rule: ItRule::Fixed("run_requirement_items"),
}];
const COMMAND_DEPENDENCY_CONSUMERS: &[ItFilter] = &[ItFilter {
    package: "fsl-command",
    rule: ItRule::Fixed("dependency_handoff"),
}];
const COMMAND_TEXT_CONSUMERS: &[ItFilter] = &[ItFilter {
    package: "fsl-command",
    rule: ItRule::Fixed("run_text_witness"),
}];
const COMMAND_CLI_CONSUMERS: &[ItFilter] = &[ItFilter {
    package: "fsl-command",
    rule: ItRule::Fixed("cli_contract"),
}];
const COMMAND_ALL_CONSUMERS: &[ItFilter] = &[ItFilter {
    package: "fsl-command",
    rule: ItRule::AllModules("fsl-command"),
}];
const BARE_CONSUMERS: &[ItFilter] = &[
    ItFilter {
        package: "fsl-analyze",
        rule: ItRule::Fixed("timed_"),
    },
    ItFilter {
        package: "filament-spec-language",
        rule: ItRule::Fixed("bare_"),
    },
];
/// Analyze integration modules that read concrete protocol state keys,
/// message ordinals and delivery identities through `fsl-eval` simulation.
const PROTOCOL_STATE_KEY_CONSUMERS: &[ItFilter] = &[
    ItFilter {
        package: "fsl-analyze",
        rule: ItRule::Fixed("protocol_bounded_lasso"),
    },
    ItFilter {
        package: "fsl-analyze",
        rule: ItRule::Fixed("race_freedom"),
    },
    ItFilter {
        package: "fsl-analyze",
        rule: ItRule::Fixed("native_correlation"),
    },
];
const MODEL_STATE_KEY_GUARD: &[ItFilter] = &[
    ItFilter {
        package: "fsl-analyze",
        rule: ItRule::Fixed("protocol_bounded_lasso"),
    },
    ItFilter {
        package: "fsl-analyze",
        rule: ItRule::Fixed("race_freedom"),
    },
    ItFilter {
        package: "fsl-analyze",
        rule: ItRule::Fixed("native_correlation"),
    },
    ItFilter {
        package: "fsl-analyze",
        rule: ItRule::Exact(
            "protocol_bounded_lasso::echo_cycle_keys_preserve_read_delivery_labels_and_pair_unread_steps",
        ),
    },
];
const FOUNDATION_CONSUMERS: &[ItFilter] = &[
    ItFilter {
        package: "fsl-cst",
        rule: ItRule::Fixed("cst_identity"),
    },
    ItFilter {
        package: "fsl-source",
        rule: ItRule::Fixed("quire_source"),
    },
    ItFilter {
        package: "fsl-forms",
        rule: ItRule::Fixed("source_grammar_vectors"),
    },
    ItFilter {
        package: "fsl-semantics",
        rule: ItRule::Fixed("model_identity_contracts"),
    },
    ItFilter {
        package: "fsl-package",
        rule: ItRule::Fixed("source_object_identity_rows_public"),
    },
    ItFilter {
        package: "fsl-command",
        rule: ItRule::Fixed("check_source_identity"),
    },
    ItFilter {
        package: "fsl-replay",
        rule: ItRule::Fixed("source_diagnostic_outcome"),
    },
    ItFilter {
        package: "filament-spec-language",
        rule: ItRule::Fixed("layer_crate_reexports"),
    },
];
const SOURCE_CONSUMERS: &[ItFilter] = &[
    ItFilter {
        package: "fsl-replay",
        rule: ItRule::Fixed("source_diagnostic_outcome"),
    },
    ItFilter {
        package: "fsl-command",
        rule: ItRule::Fixed("extraction_request_refusals"),
    },
    ItFilter {
        package: "fsl-command",
        rule: ItRule::Fixed("formal_source"),
    },
];
const CST_CONSUMERS: &[ItFilter] = &[
    ItFilter {
        package: "fsl-forms",
        rule: ItRule::Fixed("source_grammar_vectors"),
    },
    ItFilter {
        package: "fsl-package",
        rule: ItRule::Fixed("checked_ir_surface"),
    },
    ItFilter {
        package: "fsl-replay",
        rule: ItRule::Fixed("compile_package_facade"),
    },
    ItFilter {
        package: "fsl-replay",
        rule: ItRule::Fixed("compile_text_literals"),
    },
    ItFilter {
        package: "fsl-cst",
        rule: ItRule::Fixed("complete_cst"),
    },
    ItFilter {
        package: "fsl-cst",
        rule: ItRule::Fixed("complete_grammar"),
    },
];
const FORMS_CONSUMERS: &[ItFilter] = &[
    ItFilter {
        package: "fsl-semantics",
        rule: ItRule::Fixed("type_decisions"),
    },
    ItFilter {
        package: "fsl-eval",
        rule: ItRule::Fixed("union_value_profile"),
    },
    ItFilter {
        package: "fsl-analyze",
        rule: ItRule::Fixed("package_forms"),
    },
    ItFilter {
        package: "fsl-command",
        rule: ItRule::Fixed("fr311_s3_forms"),
    },
    ItFilter {
        package: "filament-spec-language",
        rule: ItRule::Fixed("forms_package_contracts"),
    },
];
const PACKAGE_CONSUMERS: &[ItFilter] = &[
    ItFilter {
        package: "fsl-eval",
        rule: ItRule::Fixed("checked_route_owner"),
    },
    ItFilter {
        package: "fsl-replay",
        rule: ItRule::Fixed("emit_admit_agreement"),
    },
    ItFilter {
        package: "fsl-analyze",
        rule: ItRule::Fixed("analyze_package_selection"),
    },
    ItFilter {
        package: "fsl-command",
        rule: ItRule::Fixed("run_requirement_items"),
    },
    ItFilter {
        package: "fsl-probability-check",
        rule: ItRule::Fixed("roundtrip"),
    },
    ItFilter {
        package: "fsl-command",
        rule: ItRule::Fixed("run_items"),
    },
];
const ABSTRACTION_CONSUMERS: &[ItFilter] = &[
    ItFilter {
        package: "fsl-analyze",
        rule: ItRule::Fixed("timed_"),
    },
    ItFilter {
        package: "filament-spec-language",
        rule: ItRule::Fixed("abstraction_relation_inert"),
    },
];
const TIMED_CONSUMER: &[ItFilter] = &[
    ItFilter {
        package: "fsl-analyze",
        rule: ItRule::Fixed("timed_"),
    },
    ItFilter {
        package: "fsl-analyze",
        rule: ItRule::Fixed("timed_within_200"),
    },
    ItFilter {
        package: "fsl-analyze",
        rule: ItRule::Fixed("timed_within_201"),
    },
];
const ROOT_IT_MODULES: &[ItFilter] = &[ItFilter {
    package: "filament-spec-language",
    rule: ItRule::AllModules("filament-spec-language"),
}];
const ANALYZE_IT_MODULES: &[ItFilter] = &[ItFilter {
    package: "fsl-analyze",
    rule: ItRule::AllModules("fsl-analyze"),
}];
const COMMAND_IT_MODULES: &[ItFilter] = &[ItFilter {
    package: "fsl-command",
    rule: ItRule::AllModules("fsl-command"),
}];
const LARGE_INPUTS: &[LargeInput] = &[
    LargeInput {
        package: "fsl-package",
        filter: LARGE_EMIT_FILTER,
        exact: true,
    },
    LargeInput {
        package: "fsl-package",
        filter: LARGE_FAMILIES_FILTER,
        exact: true,
    },
    LargeInput {
        package: "fsl-package",
        filter: "emit::tests::deep_bodies::a_100000_deep_body_checks_lowers_and_emits_on_a_small_stack",
        exact: true,
    },
    LargeInput {
        package: "fsl-package",
        filter: "emit::tests::deep_bodies::every_nested_form_emits_in_the_stratified_grammar_at_2_and_1000_levels",
        exact: true,
    },
    LargeInput {
        package: "fsl-package",
        filter: "emit::tests::large_cycle::a_100000_node_cycle_emits_and_reads_back_under_supplied_limits",
        exact: true,
    },
    LargeInput {
        package: "fsl-package",
        filter: "emit::tests::protocol_recursion::a_100000_member_function_protocol_cycle_is_budgeted_and_order_invariant",
        exact: true,
    },
    LargeInput {
        package: "fsl-package",
        filter: "emit::tests::protocol_recursion::a_100000_member_function_protocol_cycle_reads_back_at_i2",
        exact: true,
    },
    LargeInput {
        package: "fsl-replay",
        filter: "tc_736_a_100000_term_source_and_list_replay_to_the_proving_verdict",
        exact: false,
    },
    LargeInput {
        package: "fsl-replay",
        filter: "tc_736_a_100000_long_list_replays_under_the_raised_input_bound",
        exact: false,
    },
    LargeInput {
        package: "fsl-replay",
        filter: "tc_736_a_100000_long_list_decodes_and_walks_on_a_small_stack",
        exact: false,
    },
];
const PROJECTION_LARGE_INPUTS: &[LargeInput] = &[LargeInput {
    package: "fsl-package",
    filter: LARGE_EMIT_FILTER,
    exact: true,
}];

const RULES: &[Rule] = &[
    Rule {
        prefix: "fsl-package/src/emit.rs",
        package: Some("fsl-package"),
        lib: Some(LibRule::Fixed("emit")),
        it_filters: EMIT_CONSUMERS,
        large_input: LARGE_INPUTS,
        note: None,
        skips: &EMIT_SKIP,
        threads: Some(1),
    },
    Rule {
        prefix: "fsl-package/src/emit/",
        package: Some("fsl-package"),
        lib: Some(LibRule::Fixed("emit")),
        it_filters: EMIT_CONSUMERS,
        large_input: LARGE_INPUTS,
        note: None,
        skips: &EMIT_SKIP,
        threads: Some(1),
    },
    Rule {
        prefix: "fsl-package/src/reader_protocol_projection.rs",
        package: Some("fsl-package"),
        lib: Some(LibRule::SourceModule),
        it_filters: PACKAGE_CONSUMERS,
        large_input: PROJECTION_LARGE_INPUTS,
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-package/src/checked_v2.rs",
        package: Some("fsl-package"),
        lib: Some(LibRule::SourceModule),
        it_filters: PACKAGE_CONSUMERS,
        large_input: PROJECTION_LARGE_INPUTS,
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-forms/src/spans.rs",
        package: Some("fsl-forms"),
        lib: Some(LibRule::SourceModule),
        it_filters: FORMS_CONSUMERS,
        large_input: PROJECTION_LARGE_INPUTS,
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-analyze/src/analyze/exact.rs",
        package: Some("fsl-analyze"),
        lib: Some(LibRule::SourceModule),
        it_filters: EXACT_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-analyze/src/analyze/exact/",
        package: Some("fsl-analyze"),
        lib: Some(LibRule::SourceModule),
        it_filters: EXACT_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-analyze/src/monitor/",
        package: Some("fsl-analyze"),
        lib: Some(LibRule::SourceModule),
        it_filters: &[ItFilter {
            package: "fsl-analyze",
            rule: ItRule::Fixed("monitor_"),
        }],
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-analyze/src/zone_check/",
        package: Some("fsl-analyze"),
        lib: Some(LibRule::SourceModule),
        it_filters: TIMED_CONSUMER,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-analyze/src/model_check/hyper/",
        package: Some("fsl-analyze"),
        lib: Some(LibRule::SourceModule),
        it_filters: &[ItFilter {
            package: "fsl-analyze",
            rule: ItRule::Fixed("hyper"),
        }],
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-analyze/src/probabilistic/",
        package: Some("fsl-analyze"),
        lib: Some(LibRule::SourceModule),
        it_filters: &[ItFilter {
            package: "fsl-analyze",
            rule: ItRule::Fixed("probabilistic"),
        }],
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-analyze/src/analyze/request.rs",
        package: Some("fsl-analyze"),
        lib: Some(LibRule::SourceModule),
        it_filters: ROUTE_PARITY_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-analyze/src/analyze.rs",
        package: Some("fsl-analyze"),
        lib: Some(LibRule::SourceModule),
        it_filters: ROUTE_PARITY_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-analyze/src/analyze/document",
        package: Some("fsl-analyze"),
        lib: Some(LibRule::SourceModule),
        it_filters: ROUTE_PARITY_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-analyze/src/",
        package: Some("fsl-analyze"),
        lib: Some(LibRule::SourceModule),
        it_filters: &[
            ItFilter {
                package: "fsl-analyze",
                rule: ItRule::Fixed("monitor_"),
            },
            ItFilter {
                package: "fsl-analyze",
                rule: ItRule::Fixed("timed_"),
            },
            ItFilter {
                package: "fsl-analyze",
                rule: ItRule::Fixed("hyper"),
            },
            ItFilter {
                package: "fsl-analyze",
                rule: ItRule::Fixed("probabilistic"),
            },
        ],
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-analyze/tests/it/main.rs",
        package: Some("fsl-analyze"),
        lib: None,
        it_filters: ANALYZE_IT_MODULES,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-analyze/tests/it/",
        package: Some("fsl-analyze"),
        lib: None,
        it_filters: &[ItFilter {
            package: "fsl-analyze",
            rule: ItRule::ChangedModule,
        }],
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-replay-certificate-check/src/",
        package: Some("fsl-replay-certificate-check"),
        lib: Some(LibRule::SourceModule),
        it_filters: REPLAY_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-replay-certificate-check/src/certificate",
        package: Some("fsl-replay-certificate-check"),
        lib: Some(LibRule::SourceModule),
        it_filters: REPLAY_PROBABILITY_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-replay-certificate-check/src/probability_certificate",
        package: Some("fsl-replay-certificate-check"),
        lib: Some(LibRule::SourceModule),
        it_filters: REPLAY_PROBABILITY_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-replay-certificate-check/src/request",
        package: Some("fsl-replay-certificate-check"),
        lib: Some(LibRule::SourceModule),
        it_filters: REPLAY_PROBABILITY_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-replay/src/",
        package: Some("fsl-replay"),
        lib: Some(LibRule::SourceModule),
        it_filters: REPLAY_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-replay/src/certificate",
        package: Some("fsl-replay"),
        lib: Some(LibRule::SourceModule),
        it_filters: REPLAY_PROBABILITY_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-replay/src/probability_certificate",
        package: Some("fsl-replay"),
        lib: Some(LibRule::SourceModule),
        it_filters: REPLAY_PROBABILITY_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-replay/src/exact_probabilistic",
        package: Some("fsl-replay"),
        lib: Some(LibRule::SourceModule),
        it_filters: REPLAY_PROBABILITY_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-replay/src/spine",
        package: Some("fsl-replay"),
        lib: Some(LibRule::SourceModule),
        it_filters: REPLAY_PROBABILITY_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-replay/src/product_action.rs",
        package: Some("fsl-replay"),
        lib: Some(LibRule::SourceModule),
        it_filters: REPLAY_PROBABILITY_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-replay/src/identity.rs",
        package: Some("fsl-replay"),
        lib: Some(LibRule::SourceModule),
        it_filters: REPLAY_PROBABILITY_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-replay/src/limits.rs",
        package: Some("fsl-replay"),
        lib: Some(LibRule::SourceModule),
        it_filters: REPLAY_PROBABILITY_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-replay/src/proof_result",
        package: Some("fsl-replay"),
        lib: Some(LibRule::SourceModule),
        it_filters: REPLAY_PROBABILITY_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-replay/src/outcome",
        package: Some("fsl-replay"),
        lib: Some(LibRule::SourceModule),
        it_filters: REPLAY_PROBABILITY_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-replay/src/request",
        package: Some("fsl-replay"),
        lib: Some(LibRule::SourceModule),
        it_filters: REPLAY_PROBABILITY_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-replay/src/statistical",
        package: Some("fsl-replay"),
        lib: Some(LibRule::SourceModule),
        it_filters: REPLAY_PROBABILITY_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-replay/src/model_check/limits",
        package: Some("fsl-replay"),
        lib: Some(LibRule::SourceModule),
        it_filters: REPLAY_PROBABILITY_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-analyze/src/exact_probabilistic",
        package: Some("fsl-analyze"),
        lib: Some(LibRule::SourceModule),
        it_filters: EXACT_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-semantics-check/src/check/probabilistic",
        package: Some("fsl-semantics-check"),
        lib: Some(LibRule::SourceModule),
        it_filters: SEMANTICS_PROBABILITY_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-semantics-check/src/check/mod.rs",
        package: Some("fsl-semantics-check"),
        lib: Some(LibRule::SourceModule),
        it_filters: SEMANTICS_PROBABILITY_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-inspect/src/",
        package: Some("fsl-inspect"),
        lib: Some(LibRule::Fixed("render::tests::")),
        it_filters: INSPECT_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-command/src/command/package_run.rs",
        package: Some("fsl-command"),
        lib: Some(LibRule::SourceModule),
        it_filters: COMMAND_PACKAGE_CONSUMERS,
        large_input: &[],
        note: Some(
            "driver pin move: also run driver targets frontend_cli, binary_process, cli_contract",
        ),
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-command/src/command/requirements.rs",
        package: Some("fsl-command"),
        lib: Some(LibRule::SourceModule),
        it_filters: COMMAND_REQUIREMENT_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-command/src/command/items.rs",
        package: Some("fsl-command"),
        lib: Some(LibRule::SourceModule),
        it_filters: COMMAND_REQUIREMENT_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-command/src/command/dependency_manifest.rs",
        package: Some("fsl-command"),
        lib: Some(LibRule::SourceModule),
        it_filters: COMMAND_DEPENDENCY_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-command/src/command/replay.rs",
        package: Some("fsl-command"),
        lib: Some(LibRule::SourceModule),
        it_filters: &[
            ItFilter {
                package: "fsl-command",
                rule: ItRule::Fixed("dependency_handoff"),
            },
            ItFilter {
                package: "fsl-command",
                rule: ItRule::Fixed("run_text_witness"),
            },
        ],
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-command/src/command/monitor.rs",
        package: Some("fsl-command"),
        lib: Some(LibRule::SourceModule),
        it_filters: COMMAND_CLI_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-command/src/command/analyze.rs",
        package: Some("fsl-command"),
        lib: Some(LibRule::SourceModule),
        it_filters: COMMAND_CLI_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-command/src/command/clause.rs",
        package: Some("fsl-command"),
        lib: Some(LibRule::SourceModule),
        it_filters: COMMAND_CLI_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-command/src/command/export.rs",
        package: Some("fsl-command"),
        lib: Some(LibRule::SourceModule),
        it_filters: COMMAND_CLI_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-command/src/command/output",
        package: Some("fsl-command"),
        lib: Some(LibRule::SourceModule),
        it_filters: COMMAND_TEXT_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-command/src/command/settle.rs",
        package: Some("fsl-command"),
        lib: Some(LibRule::SourceModule),
        it_filters: COMMAND_TEXT_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-command/src/",
        package: Some("fsl-command"),
        lib: Some(LibRule::SourceModule),
        it_filters: COMMAND_ALL_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-command/tests/it/main.rs",
        package: Some("fsl-command"),
        lib: None,
        it_filters: COMMAND_IT_MODULES,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-command/tests/it/",
        package: Some("fsl-command"),
        lib: None,
        it_filters: &[ItFilter {
            package: "fsl-command",
            rule: ItRule::ChangedModule,
        }],
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "tests/it/main.rs",
        package: Some("filament-spec-language"),
        lib: None,
        it_filters: ROOT_IT_MODULES,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "tests/it/",
        package: Some("filament-spec-language"),
        lib: None,
        it_filters: &[ItFilter {
            package: "filament-spec-language",
            rule: ItRule::ChangedModule,
        }],
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-eval/src/value/expression/bare.rs",
        package: Some("fsl-eval"),
        lib: Some(LibRule::SourceModule),
        it_filters: BARE_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-semantics-check/src/check/abstraction.rs",
        package: Some("fsl-semantics-check"),
        lib: Some(LibRule::SourceModule),
        it_filters: ABSTRACTION_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-replay/src/lib.rs",
        package: Some("fsl-replay"),
        lib: None,
        it_filters: &[ItFilter {
            package: "xtask",
            rule: ItRule::LibraryExact(
                "canonical_types::tests::replay_origin_reexport_names_exact_owner_path",
            ),
        }],
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-eval/src/simulation/",
        package: Some("fsl-eval"),
        lib: Some(LibRule::SourceModule),
        it_filters: PROTOCOL_STATE_KEY_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-eval/src/simulation/model.rs",
        package: Some("fsl-eval"),
        lib: Some(LibRule::SourceModule),
        it_filters: MODEL_STATE_KEY_GUARD,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-eval/src/",
        package: Some("fsl-eval"),
        lib: Some(LibRule::SourceModule),
        it_filters: TIMED_CONSUMER,
        large_input: &[],
        note: Some("unknown fsl-eval source path: add a consumer route after reviewing its tests"),
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-semantics-check/src/",
        package: Some("fsl-semantics-check"),
        lib: Some(LibRule::SourceModule),
        it_filters: TIMED_CONSUMER,
        large_input: &[],
        note: Some("unknown fsl-semantics-check source path: add a consumer route"),
        skips: &[],
        threads: None,
    },
    facade::RULE,
    Rule {
        prefix: "xtask/",
        package: Some("xtask"),
        lib: Some(LibRule::NamedModules),
        it_filters: &[],
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-foundation/src/",
        package: Some("fsl-foundation"),
        lib: Some(LibRule::SourceModule),
        it_filters: FOUNDATION_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-source/src/",
        package: Some("fsl-source"),
        lib: Some(LibRule::SourceModule),
        it_filters: SOURCE_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-cst/src/",
        package: Some("fsl-cst"),
        lib: Some(LibRule::SourceModule),
        it_filters: CST_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-forms/src/",
        package: Some("fsl-forms"),
        lib: Some(LibRule::SourceModule),
        it_filters: FORMS_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
    Rule {
        prefix: "fsl-package/src/",
        package: Some("fsl-package"),
        lib: Some(LibRule::SourceModule),
        it_filters: PACKAGE_CONSUMERS,
        large_input: &[],
        note: None,
        skips: &[],
        threads: None,
    },
];

impl TestSelector {
    #[ix_trace_rs::string_edge]
    fn command(&self, list_only: bool) -> Vec<String> {
        let mut arguments = vec![
            "test".to_owned(),
            "--locked".to_owned(),
            "-p".to_owned(),
            self.package.clone(),
        ];
        if self.package == "fsl-semantics" {
            if let TestTarget::Integration(target) = &self.target {
                let features = if target == "it_model_dispatch" {
                    "test-support,allocation-counter-tests"
                } else {
                    "test-support"
                };
                arguments.extend(["--features".to_owned(), features.to_owned()]);
            }
        }
        if !self.features.is_empty() {
            arguments.extend(["--features".to_owned(), self.features.join(",")]);
        }
        match &self.target {
            TestTarget::Library => arguments.push("--lib".to_owned()),
            TestTarget::Integration(name) => {
                arguments.push("--test".to_owned());
                arguments.push(name.clone());
            }
        }
        if let Some(filter) = &self.filter {
            arguments.push("--".to_owned());
            arguments.push(filter.clone());
        } else if self.exact || !self.skip.is_empty() || self.threads.is_some() || list_only {
            arguments.push("--".to_owned());
        }
        if self.exact {
            arguments.push("--exact".to_owned());
        }
        for skip in &self.skip {
            arguments.push("--skip".to_owned());
            arguments.push(skip.clone());
        }
        if let Some(threads) = self.threads {
            arguments.push(format!("--test-threads={threads}"));
        }
        if list_only {
            arguments.push("--list".to_owned());
        }
        arguments
    }

    #[implements("NFR-142-AC-9")]
    fn list_arguments(&self, ignored: bool) -> Vec<OsString> {
        let mut arguments = Vec::new();
        if let Some(filter) = &self.filter {
            arguments.push(OsString::from(filter));
        }
        if self.exact {
            arguments.push(OsString::from("--exact"));
        }
        for skip in &self.skip {
            arguments.push(OsString::from("--skip"));
            arguments.push(OsString::from(skip));
        }
        if let Some(threads) = self.threads {
            arguments.push(OsString::from(format!("--test-threads={threads}")));
        }
        if ignored {
            arguments.push(OsString::from("--ignored"));
        }
        arguments.push(OsString::from("--list"));
        arguments
    }

    fn display(&self) -> String {
        let cargo = self.command(false).join(" ");
        if self.timed {
            format!("/usr/bin/time -v cargo {cargo}")
        } else {
            format!("cargo {cargo}")
        }
    }
}

struct ProcessOutput {
    success: bool,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
}

trait CommandRunner {
    fn run(
        &self,
        cwd: &Path,
        program: &OsStr,
        arguments: &[OsString],
    ) -> std::io::Result<ProcessOutput>;
}

struct SystemCommandRunner;

impl CommandRunner for SystemCommandRunner {
    fn run(
        &self,
        cwd: &Path,
        program: &OsStr,
        arguments: &[OsString],
    ) -> std::io::Result<ProcessOutput> {
        let output = Command::new(program)
            .current_dir(cwd)
            .args(arguments)
            .output()?;
        Ok(ProcessOutput {
            success: output.status.success(),
            stdout: output.stdout,
            stderr: output.stderr,
        })
    }
}

/// Print compile-first and name-filtered test commands for changed paths.
///
/// By default this only prints the recipe. With `--preflight`, each package's
/// test binaries are built once, then each filter is checked with normal and
/// ignored `--list` invocations. A filter that selects no non-ignored tests
/// fails closed.
/// `--run` executes the recipe through bounded ix-build leases and resumes
/// successful results for this head. `--affected` retains commands in the
/// PR's dependency and trace closure; `--requirement-tests` narrows test
/// selectors to exact criterion verifier claims, while
/// `--add-requirement-tests` appends those exact verifier commands. Full
/// selection remains the default.
#[implements(
    "NFR-142-AC-1",
    "NFR-142-AC-11",
    "NFR-142-AC-12",
    "NFR-142-AC-13",
    "NFR-142-AC-14"
)]
pub fn run(workspace_root: &Path, operands: &[OsString]) -> Result<String> {
    let (selected_root, selected_operands) = select_workspace(workspace_root, operands)?;
    let (options, mut selected_operands) = driver::Options::parse(&selected_operands)?;
    if options.affected && selected_operands.is_empty() {
        selected_operands = driver::diff_paths(&selected_root)?;
    }
    let paths = changed_paths(&selected_operands)?;
    let mut recipe = plan_paths(&selected_root, &paths)?;
    augment_recipe(&selected_root, &paths, &mut recipe, &SystemCommandRunner)?;
    let verification = ensure_compatible(
        workspace_root,
        &selected_root,
        &paths,
        &mut recipe,
        &SystemCommandRunner,
    )?;
    let head = verification.head.clone();
    let merge_base = verification.merge_base.clone();
    let output = run_with_verified_main(
        &selected_root,
        &selected_operands,
        &SystemCommandRunner,
        recipe,
        verification,
    )?;
    driver::finish(&selected_root, &paths, &head, &merge_base, &options, output)
}

#[implements("NFR-142-AC-1")]
#[ix_trace_rs::string_edge]
fn select_workspace(_tool_root: &Path, operands: &[OsString]) -> Result<(PathBuf, Vec<OsString>)> {
    let mut selected = None;
    let mut remaining = Vec::with_capacity(operands.len());
    let mut iter = operands.iter();
    while let Some(operand) = iter.next() {
        if operand == "--workspace" {
            if selected.is_some() {
                return Err(Error::Usage(USAGE));
            }
            selected = Some(PathBuf::from(iter.next().ok_or(Error::Usage(USAGE))?));
        } else {
            remaining.push(operand.clone());
        }
    }
    let selected = selected.ok_or(Error::Usage(USAGE))?;
    let selected = selected
        .canonicalize()
        .map_err(|error| Error::MergeGateRecipe(format!("cannot select workspace: {error}")))?;
    if !selected.join("Cargo.toml").is_file() || !selected.join("xtask/Cargo.toml").is_file() {
        return Err(Error::MergeGateRecipe(format!(
            "selected workspace {} lacks the workspace and xtask manifests",
            selected.display()
        )));
    }
    Ok((selected, remaining))
}

#[implements("NFR-142-AC-2", "NFR-142-AC-4")]
fn ensure_compatible(
    tool_root: &Path,
    target_root: &Path,
    paths: &[String],
    recipe: &mut Recipe,
    runner: &dyn CommandRunner,
) -> Result<MainCheck> {
    let same_checkout = tool_root
        .canonicalize()
        .ok()
        .zip(target_root.canonicalize().ok())
        .is_some_and(|(tool, target)| tool == target);
    if same_checkout {
        let verified = require_no_overlap(target_root, paths, recipe, runner)?;
        let mut arguments = vec![
            OsString::from("status"),
            OsString::from("--porcelain"),
            OsString::from("--"),
        ];
        arguments.extend(BUILD_INPUT_PATHS.iter().map(OsString::from));
        let dirty = runner
            .run(target_root, OsStr::new("git"), &arguments)
            .map_err(|error| {
                Error::MergeGateRecipe(format!("cannot inspect selected workspace: {error}"))
            })?;
        if !dirty.success {
            return Err(Error::MergeGateRecipe(format!(
                "cannot inspect selected workspace: {}",
                String::from_utf8_lossy(&dirty.stderr)
            )));
        }
        if !dirty.stdout.is_empty() {
            return Err(Error::MergeGateRecipe(format!(
                "selected workspace {} has uncommitted xtask build inputs",
                target_root.display()
            )));
        }
        return Ok(verified);
    }
    require_tool_on_main_history(tool_root, runner)?;
    let verified = require_no_overlap(target_root, paths, recipe, runner)?;
    let dirty = runner
        .run(
            tool_root,
            OsStr::new("git"),
            &os_args(&["status", "--porcelain"]),
        )
        .map_err(|error| {
            Error::MergeGateRecipe(format!("cannot inspect tool workspace: {error}"))
        })?;
    if !dirty.success {
        return Err(Error::MergeGateRecipe(format!(
            "cannot inspect tool workspace: {}",
            String::from_utf8_lossy(&dirty.stderr)
        )));
    }
    if !dirty.stdout.is_empty() {
        return Err(Error::MergeGateRecipe(format!(
            "tool workspace {} must be clean before reusing its prebuilt xtask",
            tool_root.display()
        )));
    }
    let tool_head = git_revision(tool_root, runner, "HEAD")?;
    let target_head = git_revision(target_root, runner, "HEAD")?;
    let mut dirty_arguments = vec![
        OsString::from("status"),
        OsString::from("--porcelain"),
        OsString::from("--"),
    ];
    dirty_arguments.extend(BUILD_INPUT_PATHS.iter().map(OsString::from));
    let target_dirty = runner
        .run(target_root, OsStr::new("git"), &dirty_arguments)
        .map_err(|error| {
            Error::MergeGateRecipe(format!("cannot inspect selected workspace: {error}"))
        })?;
    if !target_dirty.success {
        return Err(Error::MergeGateRecipe(format!(
            "cannot inspect selected workspace: {}",
            String::from_utf8_lossy(&target_dirty.stderr)
        )));
    }
    if !target_dirty.stdout.is_empty() {
        return Err(Error::MergeGateRecipe(format!(
            "selected workspace {} has uncommitted xtask build inputs",
            target_root.display()
        )));
    }
    let mut arguments = vec![
        OsString::from("diff"),
        OsString::from("--name-only"),
        OsString::from(&tool_head),
        OsString::from(&target_head),
        OsString::from("--"),
    ];
    arguments.extend(BUILD_INPUT_PATHS.iter().map(OsString::from));
    let changed = runner
        .run(target_root, OsStr::new("git"), &arguments)
        .map_err(|error| {
            Error::MergeGateRecipe(format!("cannot compare xtask build inputs: {error}"))
        })?;
    if !changed.success {
        return Err(Error::MergeGateRecipe(format!(
            "cannot compare xtask build inputs: {}",
            String::from_utf8_lossy(&changed.stderr)
        )));
    }
    if !changed.stdout.is_empty() {
        return Err(Error::MergeGateRecipe(format!(
            "prebuilt xtask is incompatible with selected workspace {}; its Git tree changes xtask build inputs relative to tool workspace {}: {}",
            target_root.display(),
            tool_root.display(),
            String::from_utf8_lossy(&changed.stdout).trim()
        )));
    }
    Ok(verified)
}

#[implements("NFR-142-AC-3")]
fn require_tool_on_main_history(tool_root: &Path, runner: &dyn CommandRunner) -> Result<()> {
    let fetch = runner
        .run(
            tool_root,
            OsStr::new("git"),
            &os_args(&[
                "fetch",
                "origin",
                "+refs/heads/main:refs/remotes/origin/main",
            ]),
        )
        .map_err(|error| Error::MergeGateRecipe(format!("cannot fetch origin/main: {error}")))?;
    if !fetch.success {
        return Err(Error::MergeGateRecipe(format!(
            "cannot fetch origin/main for tool workspace: {}",
            String::from_utf8_lossy(&fetch.stderr)
        )));
    }
    git_revision(tool_root, runner, "HEAD")?;
    git_revision(tool_root, runner, "origin/main")?;
    let ancestor = runner
        .run(
            tool_root,
            OsStr::new("git"),
            &os_args(&["merge-base", "--is-ancestor", "HEAD", "origin/main"]),
        )
        .map_err(|error| {
            Error::MergeGateRecipe(format!("cannot check tool workspace main history: {error}"))
        })?;
    if !ancestor.success {
        return Err(Error::MergeGateRecipe(
            "tool workspace HEAD must be on origin/main history before reusing its prebuilt xtask"
                .to_owned(),
        ));
    }
    Ok(())
}

#[cfg(test)]
struct RequestedPathRunner<'a> {
    inner: &'a dyn CommandRunner,
    pr_changes: Vec<u8>,
}

#[cfg(test)]
impl CommandRunner for RequestedPathRunner<'_> {
    fn run(
        &self,
        cwd: &Path,
        program: &OsStr,
        arguments: &[OsString],
    ) -> std::io::Result<ProcessOutput> {
        let mut output = self.inner.run(cwd, program, arguments)?;
        let args = arguments
            .iter()
            .map(|arg| arg.to_string_lossy())
            .collect::<Vec<_>>();
        if program == OsStr::new("git")
            && args.first().is_some_and(|arg| arg == "diff")
            && args.iter().any(|arg| arg == "-z")
            && args.last().is_some_and(|arg| arg == "HEAD")
        {
            output.stdout = self.pr_changes.clone();
        }
        Ok(output)
    }
}

#[cfg(test)]
fn run_with_runner(
    workspace_root: &Path,
    operands: &[OsString],
    runner: &dyn CommandRunner,
) -> Result<String> {
    let paths = changed_paths(operands)?;
    let mut actual_changes = Vec::new();
    for path in &paths {
        actual_changes.extend_from_slice(path.as_bytes());
        actual_changes.push(0);
    }
    let path_runner = RequestedPathRunner {
        inner: runner,
        pr_changes: actual_changes,
    };
    let mut recipe = plan_paths(workspace_root, &paths)?;
    augment_recipe(workspace_root, &paths, &mut recipe, &path_runner)?;
    let verification = require_no_overlap(workspace_root, &paths, &mut recipe, &path_runner)?;
    run_with_verified_main(workspace_root, operands, runner, recipe, verification)
}

#[ix_trace_rs::string_edge]
#[implements("NFR-142-AC-6")]
#[implements("NFR-142-AC-9")]
#[implements("NFR-142-AC-10")]
fn run_with_verified_main(
    workspace_root: &Path,
    operands: &[OsString],
    runner: &dyn CommandRunner,
    mut recipe: Recipe,
    verification: MainCheck,
) -> Result<String> {
    let (preflight_requested, operands) = match operands.split_first() {
        Some((flag, paths)) if flag.to_str() == Some("--preflight") => (true, paths),
        _ => (false, operands),
    };
    if operands.is_empty() {
        return Err(Error::Usage(USAGE));
    }
    let paths = changed_paths(operands)?;
    if paths.is_empty() {
        return Err(Error::Usage(USAGE));
    }
    let mut output = format!(
        "# PR head {}; origin/main {}; merge-base {}\nOVERLAP: {}\nVERDICT: ACCEPT (recipe paths do not overlap main changes)\n",
        verification.head,
        verification.main,
        verification.merge_base,
        if verification.overlaps.is_empty() {
            "none".to_owned()
        } else {
            verification
                .overlaps
                .iter()
                .cloned()
                .collect::<Vec<_>>()
                .join(", ")
        }
    );
    if paths.iter().all(|path| path.starts_with("spec/")) && recipe.selectors.is_empty() {
        output.push_str("NO CARGO: spec-only change.\n");
        return Ok(output);
    }
    apply_required_features(workspace_root, &mut recipe, runner)?;
    if preflight_requested {
        let selectors = recipe.selectors.iter().cloned().collect::<Vec<_>>();
        let binaries = build_test_binaries(workspace_root, &selectors, runner)?;
        for selector in selectors {
            let binary = binaries
                .get(&(selector.package.clone(), selector.target.clone()))
                .ok_or_else(|| {
                    Error::MergeGateRecipe(format!(
                        "test binary not found for {:?}",
                        selector.display()
                    ))
                })?;
            let matched = preflight(workspace_root, &selector, binary, runner)?;
            if matched == 0 {
                if selector.no_match_is_note {
                    recipe.selectors.remove(&selector);
                    recipe.notes.insert(format!(
                        "no named tests match the local module filter {:?} in {}",
                        selector.filter, selector.package
                    ));
                } else {
                    return Err(Error::MergeGateRecipe(format!(
                        "test filter {:?} matched no non-ignored tests; refusing to print a green recipe",
                        selector.display()
                    )));
                }
            }
        }
    }
    for (target, features) in compile_targets(&recipe) {
        output.push_str(&format!("{}\n", no_run_command(&target, &features)));
    }
    for selector in &recipe.selectors {
        output.push_str(&format!("{}\n", selector.display()));
    }
    for check in REPOSITORY_STATIC_CHECKS {
        output.push_str(check);
        output.push('\n');
    }
    for note in &recipe.notes {
        output.push_str(&format!("NOTE: {note}\n"));
    }
    output.push_str("cargo check --locked --workspace --all-targets\n");
    Ok(output)
}

#[implements("NFR-142-AC-5")]
fn augment_recipe(
    workspace_root: &Path,
    paths: &[String],
    recipe: &mut Recipe,
    runner: &dyn CommandRunner,
) -> Result<()> {
    for path in paths {
        if is_test_path(path) && ignore_attribute_changed(workspace_root, path, runner)? {
            add_named_library_modules(workspace_root, recipe, "xtask")?;
        }
    }
    Ok(())
}

fn changed_paths(operands: &[OsString]) -> Result<Vec<String>> {
    operands
        .iter()
        .filter(|operand| operand.to_str() != Some("--preflight"))
        .map(|operand| {
            operand
                .to_str()
                .map(normalize_path)
                .ok_or(Error::Usage(USAGE))
        })
        .collect()
}

#[implements("NFR-142-AC-5")]
fn normalize_path(path: &str) -> String {
    let normalized = path.replace('\\', "/");
    let mut start = normalized.as_str();
    while start.as_bytes().starts_with(b"./") {
        start = &start[2..];
    }
    let mut end = start.len();
    while start.as_bytes().get(end.saturating_sub(1)) == Some(&b'/') {
        end -= 1;
    }
    start[..end].to_owned()
}

#[ix_trace_rs::string_edge]
fn plan_paths(workspace_root: &Path, paths: &[String]) -> Result<Recipe> {
    let mut recipe = Recipe::default();
    for path in paths {
        if path.is_empty()
            || Path::new(path).is_absolute()
            || path.split('/').any(|part| part == "..")
        {
            return Err(Error::MergeGateRecipe(format!(
                "invalid changed path {path:?}"
            )));
        }
        if is_swept_data_path(path) {
            add_catalog_sweep(&mut recipe);
        }
        if path.starts_with("spec/") {
            recipe
                .notes
                .insert(format!("no targeted cargo tests for {path}"));
            continue;
        }
        if is_non_crate_path(path) {
            recipe
                .notes
                .insert(format!("no targeted cargo tests for {path}"));
            continue;
        }
        if !path_exists(workspace_root, path)
            && !is_virtual_path(path)
            && !is_root_shared_test_path(path)
        {
            recipe.notes.insert(format!(
                "changed path {path} is absent; using crate fallback"
            ));
            apply_crate_fallback(path, workspace_root, &mut recipe)?;
            continue;
        }
        plan_path(workspace_root, path, &mut recipe)?;
    }
    Ok(recipe)
}

#[ix_trace_rs::string_edge]
fn plan_path(workspace_root: &Path, path: &str, recipe: &mut Recipe) -> Result<()> {
    if path == "Cargo.toml" || path == "Cargo.lock" {
        apply_manifest_rule(workspace_root, recipe)?;
        return Ok(());
    }
    if matches!(path, "src/lib.rs" | "src/main.rs" | "src/mod.rs") {
        add_named_library_modules(workspace_root, recipe, "filament-spec-language")?;
        return Ok(());
    }
    if let Some(relative) = path.strip_prefix("tools/fsl-probability-check/") {
        return plan_probability_check(workspace_root, path, relative, recipe);
    }
    if is_root_shared_test_path(path) {
        return plan_root_shared_test_file(workspace_root, path, recipe);
    }
    if path.ends_with("/Cargo.toml") {
        apply_crate_fallback(path, workspace_root, recipe)?;
        return Ok(());
    }
    if is_integration_root_path(workspace_root, path) {
        // A root is not a module, so a directory's changed-module rule cannot
        // select it: such a root runs every module.
        let rule = matching_rule(path).filter(|rule| {
            !rule
                .it_filters
                .iter()
                .any(|filter| matches!(filter.rule, ItRule::ChangedModule))
        });
        if let Some(rule) = rule {
            apply_rule(workspace_root, path, rule, recipe)?;
        } else {
            add_all_it_modules(workspace_root, test_package(path), recipe)?;
        }
        return Ok(());
    }
    if path.starts_with("xtask/tests/fixtures/") {
        add_all_library_tests(recipe, "xtask");
        add_referencing_targets(workspace_root, recipe, path)?;
        return Ok(());
    }
    if path.starts_with("xtask/tests/") {
        return plan_test_path(workspace_root, path, recipe);
    }
    if path.starts_with("xtask/") {
        if path.starts_with("xtask/src/")
            && !path.ends_with("/lib.rs")
            && !path.ends_with("/main.rs")
        {
            add_library(recipe, "xtask", source_module_filter(path)?, true);
        } else {
            add_named_library_modules(workspace_root, recipe, "xtask")?;
        }
        return Ok(());
    }
    if path.contains("/tests/fixtures/") || path.contains("/tests/support/") {
        let package = path.split('/').next().unwrap_or_default();
        return add_crate_shared_file(workspace_root, recipe, package, path);
    }
    if is_test_path(path) {
        return plan_test_path(workspace_root, path, recipe);
    }
    if let Some(package) = crate_name(path) {
        if is_crate_root_path(path, package) {
            apply_crate_fallback(path, workspace_root, recipe)?;
            return Ok(());
        }
    }
    if let Some(rule) = matching_rule(path) {
        apply_rule(workspace_root, path, rule, recipe)?;
        return Ok(());
    }
    if let Some(package) = crate_name(path) {
        if path.starts_with(&format!("{package}/src/")) {
            add_library(recipe, package, source_module_filter(path)?, true);
            recipe.notes.insert(format!(
                "no explicit path rule for {path}; using its local library module"
            ));
            return Ok(());
        }
        apply_crate_fallback(path, workspace_root, recipe)?;
        return Ok(());
    }
    recipe
        .notes
        .insert(format!("no targeted cargo tests for {path}"));
    Ok(())
}

/// The checker is a tool outside the `fsl-` crate directories: a changed IT module
/// runs that module, a shared test file runs its readers, and any other change
/// (IT root, source) runs every module.
#[ix_trace_rs::string_edge]
fn plan_probability_check(
    workspace_root: &Path,
    path: &str,
    relative: &str,
    recipe: &mut Recipe,
) -> Result<()> {
    let module = relative
        .strip_prefix("tests/it/")
        .filter(|module| *module != "main.rs");
    if module.is_some() {
        return add_changed_module(workspace_root, recipe, "fsl-probability-check", path);
    }
    if relative.starts_with("tests/fixtures/") || relative.starts_with("tests/support/") {
        return add_crate_shared_file(workspace_root, recipe, "fsl-probability-check", path);
    }
    add_all_it_modules(workspace_root, "fsl-probability-check", recipe)
}

/// A `.json` or `.native` file, which the `fsl-conformance` catalog sweep reads
/// wherever it is checked in, without naming it.
#[ix_trace_rs::string_edge]
fn is_swept_data_path(path: &str) -> bool {
    path.ends_with(".json") || path.ends_with(".native")
}

/// Runs the `fsl-conformance` catalog sweep over every checked-in document and
/// source.
fn add_catalog_sweep(recipe: &mut Recipe) {
    add_integration_target(recipe, "fsl-conformance", "it", "catalog_coverage");
}

/// A file under the workspace root's `tests/support/` or `tests/fixtures/`,
/// which test targets across packages may declare by `#[path]`.
#[ix_trace_rs::string_edge]
fn is_root_shared_test_path(path: &str) -> bool {
    path.starts_with("tests/support/") || path.starts_with("tests/fixtures/")
}

/// Selects the readers of the changed root shared file in every library and
/// test target, and every test of the workspace package the file belongs to.
/// An unattributed file fails closed so the recipe cannot print a partial
/// command set.
fn plan_root_shared_test_file(
    workspace_root: &Path,
    path: &str,
    recipe: &mut Recipe,
) -> Result<()> {
    let owned = add_owning_package_tests(workspace_root, recipe, path)?;
    if add_shared_file_readers(workspace_root, recipe, path)? || owned {
        return Ok(());
    }
    Err(Error::MergeGateRecipe(format!(
        "no test target declares changed root shared file {path:?}; refusing to print a partial recipe"
    )))
}

/// Selects the readers of a crate's `tests/fixtures/**` or `tests/support/**`
/// file in every library and test target. A file no target declares, includes
/// or names runs every library test and integration module of its crate.
fn add_crate_shared_file(
    workspace_root: &Path,
    recipe: &mut Recipe,
    package: &str,
    path: &str,
) -> Result<()> {
    if add_shared_file_readers(workspace_root, recipe, path)? {
        return Ok(());
    }
    recipe.notes.insert(format!(
        "no test target declares, includes or names {path}; running every {package} library test and integration module"
    ));
    if workspace_targets(workspace_root)?
        .iter()
        .any(|target| target.package == package && target.target == TestTarget::Library)
    {
        add_all_library_tests(recipe, package);
    }
    add_all_it_modules(workspace_root, package, recipe)
}

/// Selects every test of the workspace package, other than the root package,
/// whose directory holds `path`: its library tests and every test of each of
/// its test targets. A package with no test is left to the workspace check.
/// Returns whether such a package exists.
#[ix_trace_rs::string_edge]
fn add_owning_package_tests(
    workspace_root: &Path,
    recipe: &mut Recipe,
    path: &str,
) -> Result<bool> {
    let mut owners = BTreeSet::new();
    let mut tested = BTreeSet::new();
    for target in workspace_targets(workspace_root)?.iter() {
        let owned =
            !target.manifest_dir.is_empty() && Path::new(path).starts_with(&target.manifest_dir);
        if !owned {
            continue;
        }
        owners.insert(target.package.clone());
        let walk = root_walk(workspace_root, &target.root)?;
        if walk.tests.is_empty() {
            continue;
        }
        tested.insert(target.package.clone());
        match &target.target {
            TestTarget::Library => add_all_library_tests(recipe, &target.package),
            TestTarget::Integration(test) => {
                add_whole_target(workspace_root, recipe, &target.package, test, &target.root)?
            }
        }
    }
    for package in owners.difference(&tested) {
        recipe.notes.insert(format!(
            "{package} holds no test; the workspace check compiles {path}"
        ));
    }
    Ok(!owners.is_empty())
}

/// Selects every reader of a shared file: the scopes that declare it as a
/// module and the scopes that include or name it. Returns whether any exists.
fn add_shared_file_readers(workspace_root: &Path, recipe: &mut Recipe, path: &str) -> Result<bool> {
    let declared = add_declaring_targets(workspace_root, recipe, path, Reach::DeclaringScope)?;
    let referenced = add_referencing_targets(workspace_root, recipe, path)?;
    Ok(declared || referenced)
}

#[ix_trace_rs::string_edge]
fn plan_test_path(workspace_root: &Path, path: &str, recipe: &mut Recipe) -> Result<()> {
    if path.starts_with("xtask/tests/") {
        let file = workspace_root.join(path);
        let source = fs::read_to_string(&file).map_err(|error| {
            Error::MergeGateRecipe(format!("cannot read {}: {error}", file.display()))
        })?;
        let syntax = syn::parse_file(&source).map_err(|error| {
            Error::MergeGateRecipe(format!("cannot parse {}: {error}", file.display()))
        })?;
        let mut names = Vec::new();
        collect_test_names(&syntax.items, &mut Vec::new(), &mut names);
        if names.is_empty() {
            return Err(Error::MergeGateRecipe(format!(
                "changed test file {path:?} declares no named tests"
            )));
        }
        let target = path
            .rsplit('/')
            .next()
            .and_then(|file| file.strip_suffix(".rs"))
            .ok_or_else(|| {
                Error::MergeGateRecipe(format!("changed test path {path:?} is not Rust"))
            })?;
        if target == "qualification_adapters" {
            add_target_filter(
                recipe,
                TestSelector {
                    package: "xtask".to_owned(),
                    target: TestTarget::Integration(target.to_owned()),
                    filter: None,
                    exact: false,
                    skip: Vec::new(),
                    timed: false,
                    threads: Some(2),
                    no_match_is_note: false,
                    features: Vec::new(),
                },
            );
            return Ok(());
        }
        for name in names {
            add_target_filter(
                recipe,
                TestSelector {
                    package: "xtask".to_owned(),
                    target: TestTarget::Integration(target.to_owned()),
                    filter: Some(name),
                    exact: true,
                    skip: Vec::new(),
                    timed: false,
                    threads: None,
                    no_match_is_note: false,
                    features: Vec::new(),
                },
            );
        }
        return Ok(());
    }
    if path.contains("/tests/support/") {
        return add_crate_shared_file(workspace_root, recipe, crate_name(path).unwrap_or(""), path);
    }
    if let Some(package) = crate_name(path) {
        if path.starts_with("xtask/tests/") {
            return Ok(());
        }
        if integration_path(path).is_some() {
            if let Some(rule) = matching_rule(path) {
                apply_rule(workspace_root, path, rule, recipe)?;
            } else {
                add_changed_module(workspace_root, recipe, package, path)?;
            }
            return Ok(());
        }
        if path.starts_with(&format!("{package}/src/")) {
            if let Some(rule) = matching_rule(path) {
                apply_rule(workspace_root, path, rule, recipe)?;
            } else {
                add_library(recipe, package, source_module_filter(path)?, true);
            }
            return Ok(());
        }
    }
    if integration_path(path).is_some() {
        if let Some(rule) = matching_rule(path) {
            apply_rule(workspace_root, path, rule, recipe)?;
        } else {
            add_changed_module(workspace_root, recipe, "filament-spec-language", path)?;
        }
        return Ok(());
    }
    recipe
        .notes
        .insert(format!("no targeted cargo tests for {path}"));
    Ok(())
}

#[ix_trace_rs::string_edge]
fn is_test_path(path: &str) -> bool {
    path.split('/').any(|component| component == "tests")
        || path.ends_with("_tests.rs")
        || path.ends_with("/tests.rs")
}

#[ix_trace_rs::string_edge]
fn is_non_crate_path(path: &str) -> bool {
    path == "README.md"
        || path == "Makefile"
        || path.starts_with("docs/")
        || path.starts_with(".github/")
}

#[ix_trace_rs::string_edge]
fn is_virtual_path(path: &str) -> bool {
    matches!(path, "Cargo.toml" | "Cargo.lock") || path.ends_with("/Cargo.toml")
}

fn path_exists(workspace_root: &Path, path: &str) -> bool {
    workspace_root.join(path).exists()
}

#[ix_trace_rs::string_edge]
fn crate_name(path: &str) -> Option<&str> {
    let name = path.split('/').next()?;
    (name.starts_with("fsl-") || name == "xtask").then_some(name)
}

#[ix_trace_rs::string_edge]
fn test_package(path: &str) -> &str {
    if path.starts_with("tests/") {
        "filament-spec-language"
    } else {
        path.split('/').next().unwrap_or_default()
    }
}

#[ix_trace_rs::string_edge]
fn integration_path(path: &str) -> Option<&str> {
    path.strip_prefix("tests/it/")
        .or_else(|| path.split_once("/tests/it/").map(|(_, relative)| relative))
}

fn is_crate_root_path(path: &str, package: &str) -> bool {
    ["lib.rs", "main.rs", "mod.rs"]
        .into_iter()
        .any(|file| path == format!("{package}/src/{file}"))
}

fn matching_rule(path: &str) -> Option<&'static Rule> {
    RULES
        .iter()
        .filter(|rule| path.starts_with(rule.prefix))
        .max_by_key(|rule| rule.prefix.len())
}

#[ix_trace_rs::string_edge]
fn apply_rule(workspace_root: &Path, path: &str, rule: &Rule, recipe: &mut Recipe) -> Result<()> {
    if let (Some(package), Some(lib)) = (rule.package, rule.lib) {
        match lib {
            LibRule::SourceModule => {
                add_library(recipe, package, source_module_filter(path)?, true)
            }
            LibRule::Fixed(filter) => add_target_filter(
                recipe,
                TestSelector {
                    package: package.to_owned(),
                    target: TestTarget::Library,
                    filter: Some(filter.to_owned()),
                    exact: false,
                    skip: rule.skips.iter().map(|skip| (*skip).to_owned()).collect(),
                    timed: false,
                    threads: rule.threads,
                    no_match_is_note: false,
                    features: Vec::new(),
                },
            ),
            LibRule::NamedModules => add_named_library_modules(workspace_root, recipe, package)?,
        }
    }
    apply_it_filters(workspace_root, rule.it_filters, Some(path), recipe)?;
    if path.starts_with("fsl-package/src/") {
        apply_it_filters(workspace_root, PACKAGE_CONSUMERS, None, recipe)?;
        add_package_replay_controls(recipe);
    }
    for control in rule.large_input {
        add_large_input(recipe, control);
    }
    if let Some(note) = rule.note {
        recipe.notes.insert(note.to_owned());
    }
    Ok(())
}

fn apply_it_filters(
    workspace_root: &Path,
    filters: &[ItFilter],
    changed_path: Option<&str>,
    recipe: &mut Recipe,
) -> Result<()> {
    for it_filter in filters {
        match it_filter.rule {
            ItRule::Fixed(filter) => {
                add_integration(workspace_root, recipe, it_filter.package, filter)?
            }
            ItRule::Exact(filter) => {
                add_exact_integration(workspace_root, recipe, it_filter.package, filter)?
            }
            ItRule::LibraryExact(filter) => {
                add_library_exact(workspace_root, recipe, it_filter.package, filter)?
            }
            ItRule::ChangedModule => {
                let path = changed_path.ok_or_else(|| {
                    Error::MergeGateRecipe("changed-module rule requires a path".to_owned())
                })?;
                add_changed_module(workspace_root, recipe, it_filter.package, path)?;
            }
            ItRule::AllModules(package) => add_all_it_modules(workspace_root, package, recipe)?,
        }
    }
    Ok(())
}

#[ix_trace_rs::string_edge]
fn integration_roots(package: &str) -> Vec<(String, String)> {
    let roots = match package {
        "fsl-analyze" => Some(ANALYZE_IT_ROOTS),
        "fsl-eval" => Some(EVAL_IT_ROOTS),
        "fsl-semantics" => Some(SEMANTICS_IT_ROOTS),
        "fsl-command" => Some(COMMAND_IT_ROOTS),
        "filament-spec-language" => Some(ROOT_IT_ROOTS),
        _ => None,
    };
    if let Some(roots) = roots {
        return roots
            .iter()
            .map(|(target, path)| ((*target).to_owned(), (*path).to_owned()))
            .collect();
    }
    if package == "fsl-bench" {
        return vec![(
            "property_generators".to_owned(),
            "fsl-bench/tests/it/main.rs".to_owned(),
        )];
    }
    let path = match package {
        "filament-spec-language" => "tests/it/main.rs".to_owned(),
        "fsl-probability-check" => format!("tools/{package}/tests/it/main.rs"),
        "fsl-hybrid-test-provider" => format!("tools/{package}/tests/it/main.rs"),
        _ => format!("{package}/tests/it/main.rs"),
    };
    vec![("it".to_owned(), path)]
}

fn is_integration_root_path(workspace_root: &Path, path: &str) -> bool {
    integration_roots(test_package(path))
        .iter()
        .any(|(_, root)| root == path && workspace_root.join(root).is_file())
}

/// One module file of an integration-test binary, declared by its root or by
/// another module file.
struct ModuleFile {
    path: PathBuf,
    /// The module path from the root, as libtest names it.
    name: String,
    /// Every test in the module, including those of its child module files.
    tests: Vec<String>,
    /// The files this module file itself includes or names.
    references: References,
}

/// The base an `include!`-family path is resolved against.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum IncludeBase {
    /// The directory of the file holding the macro call.
    File,
    /// The including package's directory, from `env!("CARGO_MANIFEST_DIR")`.
    Manifest,
}

/// The path argument of one `include!`, `include_str!` or `include_bytes!`
/// call: a literal, or a `concat!` of literals, possibly ending in a part that
/// is not a literal, which makes the path a prefix of the files it can read.
#[derive(Clone, Debug, Eq, PartialEq)]
struct Include {
    base: IncludeBase,
    path: String,
    exact: bool,
}

/// What one source file can read without declaring it as a module.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
struct References {
    includes: Vec<Include>,
    /// Every file name (a path component holding a `.`) in a string literal,
    /// so that a test reading a file by path names it.
    names: BTreeSet<String>,
    /// Every string literal that is a relative path of more than one
    /// component, without its leading `./` or `/` and trailing `/`, so that a
    /// test reading a directory names it.
    directories: BTreeSet<String>,
}

impl References {
    /// Whether the file in `directory` of the package in `manifest_dir` of the
    /// workspace at `workspace_root` holding these references can read
    /// `changed`: it names the file, a directory holding it relative to the
    /// workspace or the package, or includes it.
    fn read(
        &self,
        workspace_root: &Path,
        directory: &Path,
        manifest_dir: &Path,
        changed: &Path,
    ) -> bool {
        let named = changed
            .file_name()
            .and_then(OsStr::to_str)
            .is_some_and(|name| self.names.contains(name));
        let in_named_directory = self.directories.iter().any(|named| {
            [workspace_root, manifest_dir]
                .into_iter()
                .any(|base| changed.starts_with(normalize_components(&base.join(named))))
        });
        named
            || in_named_directory
            || self.includes.iter().any(|include| {
                let (base, relative) = match include.base {
                    IncludeBase::File => (directory, include.path.as_str()),
                    IncludeBase::Manifest => (manifest_dir, include.path.trim_start_matches('/')),
                };
                let resolved = normalize_components(&base.join(relative));
                if include.exact {
                    resolved == changed
                } else if relative.is_empty() || relative.ends_with('/') {
                    changed.starts_with(&resolved)
                } else {
                    changed
                        .to_string_lossy()
                        .starts_with(&*resolved.to_string_lossy())
                }
            })
    }
}

/// The string value of a literal token, or `None` for any other token.
fn string_literal(token: &proc_macro2::TokenTree) -> Option<String> {
    let proc_macro2::TokenTree::Literal(literal) = token else {
        return None;
    };
    match syn::Lit::new(literal.clone()) {
        syn::Lit::Str(value) => Some(value.value()),
        _ => None,
    }
}

/// Whether `tokens` start with `name!` followed by a group, returning the group.
fn macro_call<'a>(
    tokens: &'a [proc_macro2::TokenTree],
    name: &str,
) -> Option<&'a proc_macro2::Group> {
    match tokens {
        [proc_macro2::TokenTree::Ident(ident), proc_macro2::TokenTree::Punct(bang), proc_macro2::TokenTree::Group(group), ..]
            if *ident == name && bang.as_char() == '!' =>
        {
            Some(group)
        }
        _ => None,
    }
}

/// The path argument of an `include!`-family call, given its argument tokens.
#[ix_trace_rs::string_edge]
fn include_argument(arguments: &[proc_macro2::TokenTree]) -> Option<Include> {
    if let [literal] = arguments {
        return string_literal(literal).map(|path| Include {
            base: IncludeBase::File,
            path,
            exact: true,
        });
    }
    let parts = macro_call(arguments, "concat")?
        .stream()
        .into_iter()
        .collect::<Vec<_>>();
    let mut include = Include {
        base: IncludeBase::File,
        path: String::new(),
        exact: true,
    };
    for (index, part) in parts
        .split(
            |token| matches!(token, proc_macro2::TokenTree::Punct(comma) if comma.as_char() == ','),
        )
        .filter(|part| !part.is_empty())
        .enumerate()
    {
        let manifest = macro_call(part, "env").is_some_and(|group| {
            group
                .stream()
                .into_iter()
                .next()
                .and_then(|token| string_literal(&token))
                .is_some_and(|name| name == "CARGO_MANIFEST_DIR")
        });
        match part {
            [literal] if string_literal(literal).is_some() => {
                include
                    .path
                    .push_str(&string_literal(literal).unwrap_or_default());
            }
            _ if manifest && index == 0 => include.base = IncludeBase::Manifest,
            _ => {
                include.exact = false;
                break;
            }
        }
    }
    Some(include)
}

/// Collects the includes and named files of `stream`, at any macro depth.
#[implements("FR-356-AC-10")]
fn collect_references(stream: proc_macro2::TokenStream, references: &mut References) {
    let ControlFlow::Continue(()) =
        arch_lint::walk::token_levels(stream, (), &mut ReferenceLevels(references));
}

/// [`collect_references`] one token level at a time: each token's string
/// step, then a group's own references, then the include checks at it.
struct ReferenceLevels<'r>(&'r mut References);

impl ReferenceLevels<'_> {
    /// The includes a macro call starting at `index` names.
    fn includes(&mut self, tokens: &[proc_macro2::TokenTree], index: usize) {
        for name in ["include", "include_str", "include_bytes"] {
            if let Some(group) = macro_call(&tokens[index..], name) {
                let arguments = group.stream().into_iter().collect::<Vec<_>>();
                if let Some(include) = include_argument(&arguments) {
                    self.0.includes.push(include);
                }
            }
        }
    }
}

impl arch_lint::walk::TokenLevels for ReferenceLevels<'_> {
    type Mode = ();
    type Stop = std::convert::Infallible;

    #[ix_trace_rs::string_edge]
    fn visit(
        &mut self,
        tokens: &[proc_macro2::TokenTree],
        from: usize,
        (): &(),
    ) -> ControlFlow<Self::Stop, arch_lint::walk::Next<()>> {
        for (index, token) in tokens.iter().enumerate().skip(from) {
            if let Some(value) = string_literal(token) {
                self.0.names.extend(
                    value
                        .split(['/', '\\'])
                        .filter(|part| part.contains('.') && !matches!(*part, "." | ".."))
                        .map(str::to_owned),
                );
                let relative = value
                    .trim_start_matches("./")
                    .trim_start_matches('/')
                    .trim_end_matches('/');
                if relative.contains('/')
                    && !relative.contains(char::is_whitespace)
                    && !relative
                        .split('/')
                        .any(|part| matches!(part, "" | "." | ".."))
                {
                    self.0.directories.insert(relative.to_owned());
                }
            }
            if let proc_macro2::TokenTree::Group(_) = token {
                return ControlFlow::Continue(arch_lint::walk::Next::Descend {
                    index,
                    mode: (),
                    resume: index + 1,
                });
            }
            self.includes(tokens, index);
        }
        ControlFlow::Continue(arch_lint::walk::Next::Done)
    }

    fn after(
        &mut self,
        tokens: &[proc_macro2::TokenTree],
        index: usize,
        (): &(),
    ) -> ControlFlow<Self::Stop> {
        self.includes(tokens, index);
        ControlFlow::Continue(())
    }
}

/// The parsed file at `path` and what it includes or names.
fn parse_integration_file(path: &Path) -> Result<(syn::File, References)> {
    let source = fs::read_to_string(path).map_err(|error| {
        Error::MergeGateRecipe(format!(
            "cannot read integration test file {}: {error}",
            path.display()
        ))
    })?;
    let unparsed = |error: &dyn std::fmt::Display| {
        Error::MergeGateRecipe(format!(
            "cannot parse integration test file {}: {error}",
            path.display()
        ))
    };
    let syntax = syn::parse_file(&source).map_err(|error| unparsed(&error))?;
    let stream = source
        .parse::<proc_macro2::TokenStream>()
        .map_err(|error| unparsed(&error))?;
    let mut references = References::default();
    collect_references(stream, &mut references);
    Ok((syntax, references))
}

/// `path` with its `.` and `..` components resolved by name, so that a
/// `#[path]` module compares equal to the changed path that names its file.
fn normalize_components(path: &Path) -> PathBuf {
    let mut normal = PathBuf::new();
    for component in path.components() {
        match component {
            Component::CurDir => {}
            Component::ParentDir => {
                normal.pop();
            }
            other => normal.push(other),
        }
    }
    normal
}

/// The module tree of one target root.
struct RootWalk {
    /// Every out-of-line module file, in declaration order.
    files: Arc<[ModuleFile]>,
    /// Every test of the target, wherever it is declared.
    tests: Vec<String>,
    /// The files the root file itself includes or names.
    references: References,
}

/// One root's cache slot: empty until a walk of that root succeeds.
type WalkSlot = Arc<Mutex<Option<Arc<RootWalk>>>>;

/// The walks this process has made, keyed by the root file's full path, so that
/// workspaces never share one. A recipe run does not write sources, so a walk
/// stays current for the life of the process.
static MODULE_WALKS: Mutex<BTreeMap<PathBuf, WalkSlot>> = Mutex::new(BTreeMap::new());

/// Every module file of the integration binary rooted at `root`.
fn integration_module_files(workspace_root: &Path, root: &str) -> Result<Arc<[ModuleFile]>> {
    Ok(Arc::clone(&root_walk(workspace_root, root)?.files))
}

/// The module tree of the target rooted at `root`, parsed on the first request
/// for it. A failed walk is not kept.
fn root_walk(workspace_root: &Path, root: &str) -> Result<Arc<RootWalk>> {
    let path = workspace_root.join(root);
    let slot = Arc::clone(
        MODULE_WALKS
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .entry(path.clone())
            .or_default(),
    );
    // Only this root's slot is held while parsing: other roots walk in
    // parallel, and concurrent requests for this one wait for one walk.
    let mut cached = slot.lock().unwrap_or_else(PoisonError::into_inner);
    if let Some(files) = cached.as_ref() {
        return Ok(Arc::clone(files));
    }
    let (syntax, references) = parse_integration_file(&path)?;
    let directory = path.parent().unwrap_or(workspace_root);
    let mut walk = ModuleWalk::default();
    let tests = walk.items(syntax.items, directory, directory)?;
    let root_walk = Arc::new(RootWalk {
        files: walk.files.into(),
        tests,
        references,
    });
    *cached = Some(Arc::clone(&root_walk));
    Ok(root_walk)
}

/// A library or test target of a workspace package, by its root file relative
/// to the workspace root.
#[derive(Clone, Debug, Eq, PartialEq)]
struct TargetRoot {
    package: String,
    target: TestTarget,
    root: String,
    /// The package directory, relative to the workspace root.
    manifest_dir: String,
}

/// The test targets of each workspace this process has planned for, keyed by
/// the workspace root as given. A recipe run does not change manifests.
static WORKSPACE_TARGETS: Mutex<BTreeMap<PathBuf, Arc<[TargetRoot]>>> = Mutex::new(BTreeMap::new());

/// Every library and test target Cargo builds for the workspace, read from
/// `cargo metadata` on the first request. Holding the lock while Cargo runs
/// makes concurrent requests wait for one read.
fn workspace_targets(workspace_root: &Path) -> Result<Arc<[TargetRoot]>> {
    let mut known = WORKSPACE_TARGETS
        .lock()
        .unwrap_or_else(PoisonError::into_inner);
    if let Some(targets) = known.get(workspace_root) {
        return Ok(Arc::clone(targets));
    }
    let metadata = cargo_metadata(workspace_root, &SystemCommandRunner)?;
    let targets: Arc<[TargetRoot]> = target_roots(&metadata)?.into();
    known.insert(workspace_root.to_path_buf(), Arc::clone(&targets));
    Ok(targets)
}

/// The library and test targets in `metadata`, each root relative to the
/// metadata's workspace root. A library is a target rooted at `lib.rs`.
#[ix_trace_rs::string_edge]
fn target_roots(metadata: &driver::Metadata) -> Result<Vec<TargetRoot>> {
    let workspace_root = metadata.workspace_root.as_deref().ok_or_else(|| {
        Error::MergeGateRecipe("cargo metadata names no workspace root".to_owned())
    })?;
    let mut targets = Vec::new();
    for package in &metadata.packages {
        for target in &package.targets {
            let kind = if target.kind.contains(&driver::TargetKind::Test) {
                TestTarget::Integration(target.name.clone())
            } else if target
                .src_path
                .file_name()
                .is_some_and(|name| name == "lib.rs")
            {
                TestTarget::Library
            } else {
                continue;
            };
            let root = target
                .src_path
                .strip_prefix(workspace_root)
                .ok()
                .and_then(Path::to_str)
                .ok_or_else(|| {
                    Error::MergeGateRecipe(format!(
                        "target {} of {} is outside workspace root {}",
                        target.src_path.display(),
                        package.name,
                        workspace_root.display()
                    ))
                })?;
            let manifest_dir = package
                .manifest_path
                .parent()
                .and_then(|directory| directory.strip_prefix(workspace_root).ok())
                .and_then(Path::to_str)
                .ok_or_else(|| {
                    Error::MergeGateRecipe(format!(
                        "package {} is outside workspace root {}",
                        package.name,
                        workspace_root.display()
                    ))
                })?;
            targets.push(TargetRoot {
                package: package.name.clone(),
                target: kind,
                root: root.to_owned(),
                manifest_dir: manifest_dir.to_owned(),
            });
        }
    }
    Ok(targets)
}

/// A walk of one binary's module tree, in declaration order.
#[derive(Default)]
struct ModuleWalk {
    modules: Vec<String>,
    files: Vec<ModuleFile>,
    /// The module files open on the walk's current path, so that a
    /// `#[path]` cycle is refused instead of walked forever.
    open: BTreeSet<PathBuf>,
}

/// One open module of a [`ModuleWalk`].
struct WalkModule {
    /// The directory a `#[path]` in the module is relative to.
    path_base: PathBuf,
    /// The directory a module file without one lives in.
    child_base: PathBuf,
    /// The module's tests so far, its child modules' included.
    tests: Vec<String>,
    /// The module's own file and what it references, for an out-of-line
    /// module.
    file: Option<(PathBuf, References)>,
    /// The file the module is written in: its own file, or for an inline
    /// module its parent's; `None` in the root file.
    source: Option<PathBuf>,
}

impl ModuleWalk {
    /// Returns the tests of `items`. A `#[path]` among them is relative to
    /// `path_base`, and a module without one is a file under `child_base`.
    #[implements("FR-356-AC-10")]
    fn items(
        &mut self,
        items: Vec<syn::Item>,
        path_base: &Path,
        child_base: &Path,
    ) -> Result<Vec<String>> {
        let root = WalkModule {
            path_base: path_base.to_path_buf(),
            child_base: child_base.to_path_buf(),
            tests: Vec::new(),
            file: None,
            source: None,
        };
        let mut tests = Vec::new();
        let mut visitor = ModuleWalkVisitor {
            walk: self,
            tests: &mut tests,
        };
        match arch_lint::walk::walk_modules(root, items, &mut visitor) {
            ControlFlow::Continue(()) => Ok(tests),
            ControlFlow::Break(error) => Err(error),
        }
    }

    /// Reads the file of the out-of-line `module`, declared in `declaring`
    /// (`None` for the root file), and returns it as an open module with its
    /// items. A file already open on the walk's path is refused: the
    /// declaration closes a `#[path]` cycle.
    #[implements("FR-356-AC-10")]
    fn file(
        &mut self,
        module: &syn::ItemMod,
        name: &str,
        declaring: Option<&Path>,
        path_base: &Path,
        child_base: &Path,
    ) -> Result<(WalkModule, Vec<syn::Item>)> {
        let explicit = module.attrs.iter().find_map(path_attribute);
        // A `mod.rs` owns its directory. Any other module file, including a
        // `#[path]` file, keeps children in a directory named after the module.
        let (file, owns_directory) = match explicit {
            Some(relative) => {
                let file = path_base.join(relative);
                let owns_directory = file.file_name().is_some_and(|name| name == "mod.rs");
                (file, owns_directory)
            }
            None => {
                let file = child_base.join(format!("{name}.rs"));
                if file.exists() {
                    (file, false)
                } else {
                    (child_base.join(name).join("mod.rs"), true)
                }
            }
        };
        let file = normalize_components(&file);
        if self.open.contains(&file) {
            let declaring = declaring.map_or_else(
                || "the root file".to_owned(),
                |declaring| declaring.display().to_string(),
            );
            return Err(Error::MergeGateRecipe(format!(
                "{declaring} declares module `{name}` as {}, which is already open on \
                 its module path: a `#[path]` cycle",
                file.display()
            )));
        }
        let (syntax, references) = parse_integration_file(&file)?;
        let directory = file.parent().map(Path::to_path_buf).unwrap_or_default();
        let children = if owns_directory {
            directory.clone()
        } else {
            directory.join(name)
        };
        self.open.insert(file.clone());
        Ok((
            WalkModule {
                path_base: directory,
                child_base: children,
                tests: Vec::new(),
                source: Some(file.clone()),
                file: Some((file, references)),
            },
            syntax.items,
        ))
    }
}

/// [`ModuleWalk::items`]'s visitor: `tests` receives the root's tests.
struct ModuleWalkVisitor<'w, 't> {
    walk: &'w mut ModuleWalk,
    tests: &'t mut Vec<String>,
}

impl arch_lint::walk::ModuleVisitor for ModuleWalkVisitor<'_, '_> {
    type Ctx = WalkModule;
    type Stop = Error;

    fn module(
        &mut self,
        module: &syn::ItemMod,
        inline: bool,
        parent: &mut WalkModule,
    ) -> ControlFlow<Error, arch_lint::walk::Entry<WalkModule>> {
        let name = module.ident.to_string();
        self.walk.modules.push(name.clone());
        if inline {
            let directory = parent.child_base.join(&name);
            return ControlFlow::Continue(arch_lint::walk::Entry::Inline(WalkModule {
                path_base: directory.clone(),
                child_base: directory,
                tests: Vec::new(),
                file: None,
                source: parent.source.clone(),
            }));
        }
        match self.walk.file(
            module,
            &name,
            parent.source.as_deref(),
            &parent.path_base,
            &parent.child_base,
        ) {
            Ok((child, items)) => ControlFlow::Continue(arch_lint::walk::Entry::File(child, items)),
            Err(error) => ControlFlow::Break(error),
        }
    }

    fn item(&mut self, item: syn::Item, module: &mut WalkModule) -> ControlFlow<Error> {
        collect_test_names(
            std::slice::from_ref(&item),
            &mut self.walk.modules,
            &mut module.tests,
        );
        ControlFlow::Continue(())
    }

    fn exit_module(
        &mut self,
        module: WalkModule,
        parent: Option<&mut WalkModule>,
    ) -> ControlFlow<Error> {
        let Some(parent) = parent else {
            *self.tests = module.tests;
            return ControlFlow::Continue(());
        };
        if let Some((path, references)) = module.file {
            self.walk.open.remove(&path);
            self.walk.files.push(ModuleFile {
                path,
                name: self.walk.modules.join("::"),
                tests: module.tests.clone(),
                references,
            });
        }
        self.walk.modules.pop();
        parent.tests.extend(module.tests);
        ControlFlow::Continue(())
    }
}

/// The top-level modules of the binary rooted at `root` that hold a test, each
/// with its tests.
#[ix_trace_rs::string_edge]
#[implements("FR-356-AC-10")]
fn modules_in_root(
    workspace_root: &Path,
    package: &str,
    target: &str,
    root: &str,
) -> Result<Vec<(String, Vec<String>)>> {
    let root_walk = root_walk(workspace_root, root)?;
    let mut modules = root_walk
        .files
        .iter()
        .filter(|module| !module.name.contains("::") && !module.tests.is_empty())
        .map(|module| (module.name.clone(), module.tests.clone()))
        .collect::<Vec<_>>();
    let root_tests = root_walk
        .tests
        .iter()
        .filter(|test| !test.contains("::"))
        .cloned()
        .collect::<Vec<_>>();
    if !root_tests.is_empty() {
        modules.push((String::new(), root_tests));
    }
    if modules.is_empty() {
        return Err(Error::MergeGateRecipe(format!(
            "no selectable integration tests found in {} ({package} --test {target})",
            workspace_root.join(root).display()
        )));
    }
    Ok(modules)
}

#[implements("FR-356-AC-10")]
fn add_target_modules(
    workspace_root: &Path,
    recipe: &mut Recipe,
    package: &str,
    target: &str,
    root: &str,
) -> Result<()> {
    let modules = modules_in_root(workspace_root, package, target, root)?;
    if modules.iter().any(|(module, _)| module.is_empty()) {
        add_unfiltered_target(recipe, package, target);
        return Ok(());
    }
    for (module, _) in modules {
        add_integration_target(recipe, package, target, module);
    }
    Ok(())
}

/// Selects what a changed integration module file can affect in every target
/// that declares it. A file no test target declares fails closed.
fn add_changed_module(
    workspace_root: &Path,
    recipe: &mut Recipe,
    package: &str,
    path: &str,
) -> Result<()> {
    if add_declaring_targets(workspace_root, recipe, path, Reach::Module)? {
        Ok(())
    } else {
        Err(Error::MergeGateRecipe(format!(
            "no {package} integration target declares changed file {path:?}; refusing to print a recipe that would run none of its tests"
        )))
    }
}

/// What a changed module file can break in a test target that declares it.
#[derive(Clone, Copy)]
enum Reach {
    /// The declared module, or every test of the target when neither the file
    /// nor its child files hold a test.
    Module,
    /// Every test of the top-level module that declares the file, or of the
    /// whole target when its root, or a top-level module with no test,
    /// declares it: a shared file's items are used beside it, not only by its
    /// own tests.
    DeclaringScope,
}

/// Selects the tests that can read the module file at `path`, in every library
/// and test target of the workspace: in a test target, what `reach` gives; in a
/// library, every library test. Returns whether any target declares it.
fn add_declaring_targets(
    workspace_root: &Path,
    recipe: &mut Recipe,
    path: &str,
    reach: Reach,
) -> Result<bool> {
    let changed = normalize_components(&workspace_root.join(path));
    let mut declared = false;
    for target in workspace_targets(workspace_root)?.iter() {
        let walk = root_walk(workspace_root, &target.root)?;
        for module in walk.files.iter().filter(|module| module.path == changed) {
            declared = true;
            let TestTarget::Integration(test) = &target.target else {
                add_all_library_tests(recipe, &target.package);
                continue;
            };
            let scope = match reach {
                Reach::Module if module.tests.is_empty() => None,
                Reach::Module => Some(module.name.as_str()),
                Reach::DeclaringScope => module
                    .name
                    .split_once("::")
                    .map(|(top_level, _)| top_level)
                    .filter(|top_level| {
                        walk.files
                            .iter()
                            .any(|file| file.name == *top_level && !file.tests.is_empty())
                    }),
            };
            match scope {
                Some(scope) => add_integration_target(recipe, &target.package, test, scope),
                None => {
                    add_whole_target(workspace_root, recipe, &target.package, test, &target.root)?
                }
            }
        }
    }
    Ok(declared)
}

/// Selects the tests that can read `path` without declaring it as a module: in
/// every library and test target, each file that includes it by an
/// `include!`-family literal or names it in a string literal. A library reader
/// runs every library test; a test reader runs its top-level module, or every
/// test of the target when its root, or a top-level module with no test, holds
/// the reference. Returns whether any target reads it.
fn add_referencing_targets(workspace_root: &Path, recipe: &mut Recipe, path: &str) -> Result<bool> {
    let changed = normalize_components(&workspace_root.join(path));
    let mut referenced = false;
    for target in workspace_targets(workspace_root)?.iter() {
        let walk = root_walk(workspace_root, &target.root)?;
        let manifest_dir = normalize_components(&workspace_root.join(&target.manifest_dir));
        let workspace = normalize_components(workspace_root);
        let root_file = normalize_components(&workspace_root.join(&target.root));
        let mut scopes = BTreeSet::new();
        if walk.references.read(
            &workspace,
            root_file.parent().unwrap_or(workspace_root),
            &manifest_dir,
            &changed,
        ) {
            scopes.insert(None);
        }
        for module in walk.files.iter() {
            let directory = module.path.parent().unwrap_or(workspace_root);
            if module
                .references
                .read(&workspace, directory, &manifest_dir, &changed)
            {
                let top_level = module.name.split("::").next().unwrap_or_default();
                let tested = walk
                    .files
                    .iter()
                    .any(|file| file.name == top_level && !file.tests.is_empty());
                scopes.insert(tested.then(|| top_level.to_owned()));
            }
        }
        if scopes.is_empty() {
            continue;
        }
        referenced = true;
        let TestTarget::Integration(test) = &target.target else {
            add_all_library_tests(recipe, &target.package);
            continue;
        };
        if scopes.contains(&None) {
            add_whole_target(workspace_root, recipe, &target.package, test, &target.root)?;
            continue;
        }
        for scope in scopes.into_iter().flatten() {
            add_integration_target(recipe, &target.package, test, scope);
        }
    }
    Ok(referenced)
}

/// Selects every test of the target rooted at `root`: one filter per top-level
/// module when those modules hold all of its tests, else the unfiltered target.
/// A target with no test fails closed.
#[ix_trace_rs::string_edge]
fn add_whole_target(
    workspace_root: &Path,
    recipe: &mut Recipe,
    package: &str,
    target: &str,
    root: &str,
) -> Result<()> {
    let walk = root_walk(workspace_root, root)?;
    let in_modules = walk
        .files
        .iter()
        .filter(|module| !module.name.contains("::"))
        .map(|module| module.tests.len())
        .sum::<usize>();
    if walk.tests.is_empty() {
        return Err(Error::MergeGateRecipe(format!(
            "{package} --test {target} declares a changed file but holds no test; refusing to print a recipe that would run none"
        )));
    }
    if in_modules == walk.tests.len() {
        add_target_modules(workspace_root, recipe, package, target, root)
    } else {
        add_unfiltered_target(recipe, package, target);
        Ok(())
    }
}

fn add_unfiltered_target(recipe: &mut Recipe, package: &str, target: &str) {
    add_target_filter(
        recipe,
        TestSelector {
            package: package.to_owned(),
            target: TestTarget::Integration(target.to_owned()),
            filter: None,
            exact: false,
            skip: Vec::new(),
            timed: false,
            threads: None,
            no_match_is_note: false,
            features: Vec::new(),
        },
    );
}

fn add_all_library_tests(recipe: &mut Recipe, package: &str) {
    add_target_filter(
        recipe,
        TestSelector {
            package: package.to_owned(),
            target: TestTarget::Library,
            filter: None,
            exact: false,
            skip: Vec::new(),
            timed: false,
            threads: None,
            no_match_is_note: false,
            features: Vec::new(),
        },
    );
}

fn add_all_it_modules(workspace_root: &Path, package: &str, recipe: &mut Recipe) -> Result<()> {
    let roots = integration_roots(package);
    let existing = roots
        .iter()
        .filter(|(_, root)| workspace_root.join(root).is_file())
        .collect::<Vec<_>>();
    if existing.is_empty() {
        add_named_library_modules(workspace_root, recipe, package)?;
        recipe.notes.insert(format!(
            "{package} has no integration-test target; falling back to its library tests"
        ));
        return Ok(());
    }
    for (target, root) in existing {
        add_target_modules(workspace_root, recipe, package, target, root)?;
    }
    Ok(())
}

#[cfg(test)]
fn top_level_integration_modules(
    workspace_root: &Path,
    package: &str,
) -> Result<Vec<(String, String)>> {
    let mut modules = Vec::new();
    for (target, root) in integration_roots(package) {
        if workspace_root.join(&root).is_file() {
            modules.extend(
                modules_in_root(workspace_root, package, &target, &root)?
                    .into_iter()
                    .map(|(module, _)| (target.clone(), module)),
            );
        }
    }
    if modules.is_empty() {
        return Err(Error::MergeGateRecipe(format!(
            "no named integration modules found for {package}"
        )));
    }
    Ok(modules)
}

fn path_attribute(attribute: &syn::Attribute) -> Option<String> {
    if !attribute.path().is_ident("path") {
        return None;
    }
    match &attribute.meta {
        syn::Meta::NameValue(value) => match &value.value {
            syn::Expr::Lit(syn::ExprLit {
                lit: syn::Lit::Str(path),
                ..
            }) => Some(path.value()),
            _ => None,
        },
        _ => None,
    }
}

fn apply_manifest_rule(workspace_root: &Path, recipe: &mut Recipe) -> Result<()> {
    for it_filter in EMIT_CONSUMERS {
        if let ItRule::Fixed(filter) = it_filter.rule {
            add_integration(workspace_root, recipe, it_filter.package, filter)?;
        }
    }
    for filters in [
        FOUNDATION_CONSUMERS,
        SOURCE_CONSUMERS,
        CST_CONSUMERS,
        FORMS_CONSUMERS,
        PACKAGE_CONSUMERS,
    ] {
        apply_it_filters(workspace_root, filters, None, recipe)?;
    }
    add_package_replay_controls(recipe);
    recipe.notes.insert(
        "manifest or lockfile change: run workspace check and named consumer controls".to_owned(),
    );
    Ok(())
}

#[ix_trace_rs::string_edge]
fn apply_crate_fallback(path: &str, workspace_root: &Path, recipe: &mut Recipe) -> Result<()> {
    let Some(package) = crate_name(path) else {
        recipe
            .notes
            .insert(format!("no crate-level rule for {path}"));
        return Ok(());
    };
    if path == "fsl-replay/src/lib.rs" {
        if let Some(rule) = matching_rule(path) {
            apply_it_filters(workspace_root, rule.it_filters, Some(path), recipe)?;
        }
    }
    if matches!(path, "src/lib.rs" | "src/main.rs" | "src/mod.rs") {
        add_named_library_modules(workspace_root, recipe, package)?;
        return Ok(());
    }
    if matches!(
        package,
        "fsl-analyze" | "fsl-package" | "fsl-replay" | "fsl-replay-certificate-check" | "fsl-semantics-check" | "fsl-command"
    ) {
        match package {
            "fsl-analyze" => {
                if let Some(rule) = matching_rule("fsl-analyze/src/fallback.rs") {
                    apply_rule(workspace_root, "fsl-analyze/src/fallback.rs", rule, recipe)?;
                }
            }
            "fsl-package" => {
                if let Some(rule) = matching_rule("fsl-package/src/emit/fallback.rs") {
                    apply_rule(
                        workspace_root,
                        "fsl-package/src/emit/fallback.rs",
                        rule,
                        recipe,
                    )?;
                }
                apply_it_filters(workspace_root, PACKAGE_CONSUMERS, None, recipe)?;
                add_package_replay_controls(recipe);
            }
            "fsl-replay" | "fsl-replay-certificate-check" => {
                let fallback = format!("{package}/src/fallback.rs");
                if let Some(rule) = matching_rule(&fallback) {
                    apply_rule(workspace_root, &fallback, rule, recipe)?;
                }
                apply_it_filters(workspace_root, &[PROBABILITY_CHECK_MODULES], None, recipe)?;
                add_library(recipe, package, "execute::".to_owned(), true);
            }
            "fsl-semantics-check" => {
                if let Some(rule) = matching_rule("fsl-semantics-check/src/fallback.rs") {
                    apply_rule(
                        workspace_root,
                        "fsl-semantics-check/src/fallback.rs",
                        rule,
                        recipe,
                    )?;
                }
                add_library(recipe, package, "check::".to_owned(), true);
            }
            "fsl-command" => add_all_it_modules(workspace_root, package, recipe)?,
            _ => {}
        }
        return Ok(());
    }
    if package == "xtask" {
        add_named_library_modules(workspace_root, recipe, "xtask")?;
    } else if let Some(consumers) = match package {
        "fsl-foundation" => Some(FOUNDATION_CONSUMERS),
        "fsl-source" => Some(SOURCE_CONSUMERS),
        "fsl-cst" => Some(CST_CONSUMERS),
        "fsl-forms" => Some(FORMS_CONSUMERS),
        _ => None,
    } {
        add_named_library_modules(workspace_root, recipe, package)?;
        apply_it_filters(workspace_root, consumers, None, recipe)?;
    } else if matches!(package, "fsl-eval" | "fsl-semantics-check") {
        add_library(
            recipe,
            package,
            source_module_filter(path).unwrap_or_else(|_| "check::".to_owned()),
            true,
        );
        for it_filter in TIMED_CONSUMER {
            if let ItRule::Fixed(filter) = it_filter.rule {
                add_integration(workspace_root, recipe, it_filter.package, filter)?;
            }
        }
        recipe.notes.insert(format!(
            "unknown {package} source path; added timed analyzer consumer control"
        ));
    } else {
        add_named_library_modules(workspace_root, recipe, package)?;
    }
    Ok(())
}

fn add_target_filter(recipe: &mut Recipe, selector: TestSelector) {
    recipe.selectors.insert(selector);
}

fn add_library(recipe: &mut Recipe, package: &str, filter: String, no_match_is_note: bool) {
    add_target_filter(
        recipe,
        TestSelector {
            package: package.to_owned(),
            target: TestTarget::Library,
            filter: Some(filter),
            exact: false,
            skip: Vec::new(),
            timed: false,
            threads: None,
            no_match_is_note,
            features: Vec::new(),
        },
    );
}

fn add_library_exact(
    workspace_root: &Path,
    recipe: &mut Recipe,
    package: &str,
    filter: &str,
) -> Result<()> {
    let root = library_root(package);
    let root = root.to_string_lossy();
    let walk = root_walk(workspace_root, &root)?;
    if !walk.tests.iter().any(|test| test == filter) {
        return Err(Error::MergeGateRecipe(format!(
            "test filter {filter:?} matches no test in {package} library; refusing to print a recipe that would run nothing"
        )));
    }
    add_target_filter(
        recipe,
        TestSelector {
            package: package.to_owned(),
            target: TestTarget::Library,
            filter: Some(filter.to_owned()),
            exact: true,
            skip: Vec::new(),
            timed: false,
            threads: Some(4),
            no_match_is_note: false,
            features: Vec::new(),
        },
    );
    Ok(())
}

fn add_package_replay_controls(recipe: &mut Recipe) {
    add_target_filter(
        recipe,
        TestSelector {
            package: "fsl-replay".to_owned(),
            target: TestTarget::Library,
            filter: Some(
                "tc_736_a_100000_term_source_and_list_replay_to_the_proving_verdict".to_owned(),
            ),
            exact: false,
            skip: Vec::new(),
            timed: false,
            threads: None,
            no_match_is_note: true,
            features: Vec::new(),
        },
    );
}

/// A workspace package's library root, relative to the workspace root.
#[ix_trace_rs::string_edge]
fn library_root(package: &str) -> PathBuf {
    match package {
        "filament-spec-language" => PathBuf::from("src/lib.rs"),
        "xtask" => PathBuf::from("xtask/src/lib.rs"),
        "fsl-probability-check" => PathBuf::from("tools/fsl-probability-check/src/lib.rs"),
        _ => PathBuf::from(package).join("src/lib.rs"),
    }
}

#[ix_trace_rs::string_edge]
fn add_named_library_modules(
    workspace_root: &Path,
    recipe: &mut Recipe,
    package: &str,
) -> Result<()> {
    let root = library_root(package);
    let source = fs::read_to_string(workspace_root.join(&root)).map_err(|error| {
        Error::MergeGateRecipe(format!(
            "cannot read library root {} for named test selection: {error}",
            root.display()
        ))
    })?;
    let file = syn::parse_file(&source).map_err(|error| {
        Error::MergeGateRecipe(format!(
            "cannot parse library root {} for named test selection: {error}",
            root.display()
        ))
    })?;
    let mut modules = file
        .items
        .iter()
        .filter_map(|item| match item {
            syn::Item::Mod(module) => Some(module.ident.to_string()),
            _ => None,
        })
        .collect::<BTreeSet<_>>();
    if modules.is_empty() {
        return Err(Error::MergeGateRecipe(format!(
            "no named modules found in {} for test selection",
            root.display()
        )));
    }
    for module in std::mem::take(&mut modules) {
        add_library(recipe, package, format!("{module}::"), true);
    }
    Ok(())
}

fn add_integration(
    workspace_root: &Path,
    recipe: &mut Recipe,
    package: &str,
    filter: impl Into<String>,
) -> Result<()> {
    let filter = filter.into();
    let targets = integration_targets_for_filter(workspace_root, package, &filter)?;
    for target in targets {
        add_integration_target(recipe, package, &target, filter.clone());
    }
    Ok(())
}

fn add_exact_integration(
    workspace_root: &Path,
    recipe: &mut Recipe,
    package: &str,
    filter: &str,
) -> Result<()> {
    let targets = integration_targets_for_exact_filter(workspace_root, package, filter)?;
    for target in targets {
        add_target_filter(
            recipe,
            TestSelector {
                package: package.to_owned(),
                target: TestTarget::Integration(target),
                filter: Some(filter.to_owned()),
                exact: true,
                skip: Vec::new(),
                timed: false,
                threads: Some(4),
                no_match_is_note: false,
                features: Vec::new(),
            },
        );
    }
    Ok(())
}

#[implements("FR-356-AC-10")]
fn integration_targets_for_filter(
    workspace_root: &Path,
    package: &str,
    filter: &str,
) -> Result<Vec<String>> {
    let mut targets = BTreeSet::new();
    for (target, root) in integration_roots(package) {
        if !workspace_root.join(&root).is_file() {
            continue;
        }
        let root_tests_match = root_walk(workspace_root, &root)?
            .tests
            .iter()
            .any(|test| !test.contains("::") && test.contains(filter));
        if root_tests_match
            || modules_in_root(workspace_root, package, &target, &root)?
                .into_iter()
                .any(|(_, tests)| tests.iter().any(|test| test.contains(filter)))
        {
            targets.insert(target);
        }
    }
    if targets.is_empty() {
        return Err(Error::MergeGateRecipe(format!(
            "test filter {filter:?} matches no test in any {package} integration target; refusing to print a recipe that would run nothing"
        )));
    }
    Ok(targets.into_iter().collect())
}

fn integration_targets_for_exact_filter(
    workspace_root: &Path,
    package: &str,
    filter: &str,
) -> Result<Vec<String>> {
    let mut targets = BTreeSet::new();
    for (target, root) in integration_roots(package) {
        if !workspace_root.join(&root).is_file() {
            continue;
        }
        if modules_in_root(workspace_root, package, &target, &root)?
            .into_iter()
            .any(|(_, tests)| tests.iter().any(|test| test == filter))
        {
            targets.insert(target);
        }
    }
    if targets.is_empty() {
        return Err(Error::MergeGateRecipe(format!(
            "exact test filter {filter:?} matches no test in any {package} integration target; refusing to print a recipe that would run nothing"
        )));
    }
    Ok(targets.into_iter().collect())
}

fn add_integration_target(
    recipe: &mut Recipe,
    package: &str,
    target: &str,
    filter: impl Into<String>,
) {
    add_target_filter(
        recipe,
        TestSelector {
            package: package.to_owned(),
            target: TestTarget::Integration(target.to_owned()),
            filter: Some(filter.into()),
            exact: false,
            skip: Vec::new(),
            timed: false,
            threads: None,
            no_match_is_note: false,
            features: Vec::new(),
        },
    );
}

fn add_large_input(recipe: &mut Recipe, input: &LargeInput) {
    add_target_filter(
        recipe,
        TestSelector {
            package: input.package.to_owned(),
            target: TestTarget::Library,
            filter: Some(input.filter.to_owned()),
            exact: input.exact,
            skip: Vec::new(),
            timed: true,
            threads: Some(1),
            no_match_is_note: false,
            features: Vec::new(),
        },
    );
}

fn compile_targets(recipe: &Recipe) -> BTreeMap<(String, TestTarget), Vec<String>> {
    recipe
        .selectors
        .iter()
        .map(|selector| {
            (
                (selector.package.clone(), selector.target.clone()),
                selector.features.clone(),
            )
        })
        .collect()
}

/// The cargo features the `[[test]]` target `target` requires,
/// read from the `required-features` of the matching `[[test]]` target in
/// `cargo metadata` output. Library targets declare none.
fn target_required_features(
    metadata: &driver::Metadata,
    package: &str,
    target: &TestTarget,
) -> Vec<String> {
    let TestTarget::Integration(name) = target else {
        return Vec::new();
    };
    let features = metadata
        .packages
        .iter()
        .filter(|candidate| candidate.name == package)
        .flat_map(|candidate| &candidate.targets)
        .filter(|candidate| {
            candidate.name == *name && candidate.kind.contains(&driver::TargetKind::Test)
        })
        .flat_map(|candidate| candidate.required_features.iter().cloned())
        .collect::<BTreeSet<_>>();
    features.into_iter().collect()
}

/// Gives every selector of a package the union of the required features of
/// that package's selected targets, so every printed command and the preflight
/// build compile the same feature set.
fn apply_required_features(
    workspace_root: &Path,
    recipe: &mut Recipe,
    runner: &dyn CommandRunner,
) -> Result<()> {
    if recipe.selectors.is_empty() {
        return Ok(());
    }
    let metadata = cargo_metadata(workspace_root, runner)?;
    let mut package_features = BTreeMap::<String, BTreeSet<String>>::new();
    for selector in &recipe.selectors {
        package_features
            .entry(selector.package.clone())
            .or_default()
            .extend(target_required_features(
                &metadata,
                &selector.package,
                &selector.target,
            ));
    }
    recipe.selectors = std::mem::take(&mut recipe.selectors)
        .into_iter()
        .map(|mut selector| {
            selector.features = package_features[&selector.package]
                .iter()
                .cloned()
                .collect();
            selector
        })
        .collect();
    Ok(())
}

/// The workspace's own packages, as `cargo metadata --no-deps` reports them.
fn cargo_metadata(workspace_root: &Path, runner: &dyn CommandRunner) -> Result<driver::Metadata> {
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| OsString::from("cargo"));
    let arguments = os_args(&["metadata", "--no-deps", "--format-version", "1"]);
    let output = runner
        .run(workspace_root, &cargo, &arguments)
        .map_err(|error| Error::MergeGateRecipe(format!("cannot run cargo metadata: {error}")))?;
    if !output.success {
        return Err(Error::MergeGateRecipe(format!(
            "cargo metadata failed: {}",
            String::from_utf8_lossy(&output.stderr)
        )));
    }
    serde_json::from_slice::<driver::Metadata>(&output.stdout)
        .map_err(|error| Error::MergeGateRecipe(format!("cargo metadata is not readable: {error}")))
}

fn no_run_command(target: &(String, TestTarget), features: &[String]) -> String {
    let mut command = format!("cargo test --locked -p {}", target.0);
    if !features.is_empty() {
        command.push_str(&format!(" --features {}", features.join(",")));
    }
    match &target.1 {
        TestTarget::Library => command.push_str(" --lib"),
        TestTarget::Integration(name) => command.push_str(&format!(" --test {name}")),
    }
    command.push_str(" --no-run");
    command
}

#[implements("NFR-142-AC-3", "NFR-142-AC-5", "NFR-142-AC-6")]
fn require_no_overlap(
    workspace_root: &Path,
    requested_paths: &[String],
    recipe: &mut Recipe,
    runner: &dyn CommandRunner,
) -> Result<MainCheck> {
    let fetch = runner
        .run(
            workspace_root,
            OsStr::new("git"),
            &os_args(&[
                "fetch",
                "origin",
                "+refs/heads/main:refs/remotes/origin/main",
            ]),
        )
        .map_err(|error| Error::MergeGateRecipe(format!("cannot fetch origin/main: {error}")))?;
    if !fetch.success {
        return Err(Error::MergeGateRecipe(format!(
            "cannot fetch origin/main: {}",
            String::from_utf8_lossy(&fetch.stderr)
        )));
    }
    let head = git_revision(workspace_root, runner, "HEAD")?;
    let main = git_revision(workspace_root, runner, "origin/main")?;
    let merge_base_output = runner
        .run(
            workspace_root,
            OsStr::new("git"),
            &os_args(&["merge-base", "HEAD", "origin/main"]),
        )
        .map_err(|error| {
            Error::MergeGateRecipe(format!("cannot find merge-base with origin/main: {error}"))
        })?;
    if !merge_base_output.success {
        return Err(Error::MergeGateRecipe(format!(
            "cannot find merge-base with origin/main: {}",
            String::from_utf8_lossy(&merge_base_output.stderr)
        )));
    }
    let merge_base = String::from_utf8_lossy(&merge_base_output.stdout)
        .trim()
        .to_owned();
    if merge_base.is_empty() {
        return Err(Error::MergeGateRecipe(
            "cannot find merge-base with origin/main: empty revision".to_owned(),
        ));
    }
    let pr_changes = runner
        .run(
            workspace_root,
            OsStr::new("git"),
            &os_args(&[
                "diff",
                "--no-renames",
                "--name-only",
                "-z",
                &merge_base,
                "HEAD",
            ]),
        )
        .map_err(|error| Error::MergeGateRecipe(format!("cannot inspect PR changes: {error}")))?;
    if !pr_changes.success {
        return Err(Error::MergeGateRecipe(format!(
            "cannot inspect PR changes: {}",
            String::from_utf8_lossy(&pr_changes.stderr)
        )));
    }
    let pr_paths = parse_nul_paths(&pr_changes.stdout)?;
    let requested_paths = requested_paths.iter().cloned().collect::<BTreeSet<_>>();
    if requested_paths != pr_paths {
        let missing = pr_paths
            .difference(&requested_paths)
            .cloned()
            .collect::<Vec<_>>();
        let extra = requested_paths
            .difference(&pr_paths)
            .cloned()
            .collect::<Vec<_>>();
        return Err(Error::MergeGateRecipe(format!(
            "supplied changed paths do not match PR Git diff; missing: {}; extra: {}",
            if missing.is_empty() {
                "none".to_owned()
            } else {
                missing.join(", ")
            },
            if extra.is_empty() {
                "none".to_owned()
            } else {
                extra.join(", ")
            }
        )));
    }
    let pr_paths = pr_paths.into_iter().collect::<Vec<_>>();
    let mut actual_recipe = plan_paths(workspace_root, &pr_paths)?;
    augment_recipe(workspace_root, &pr_paths, &mut actual_recipe, runner)?;
    recipe.selectors.extend(actual_recipe.selectors);
    recipe.notes.extend(actual_recipe.notes);
    let main_changes = runner
        .run(
            workspace_root,
            OsStr::new("git"),
            &os_args(&[
                "diff",
                "--no-renames",
                "--name-only",
                "-z",
                &merge_base,
                "origin/main",
            ]),
        )
        .map_err(|error| {
            Error::MergeGateRecipe(format!("cannot inspect origin/main changes: {error}"))
        })?;
    if !main_changes.success {
        return Err(Error::MergeGateRecipe(format!(
            "cannot inspect origin/main changes: {}",
            String::from_utf8_lossy(&main_changes.stderr)
        )));
    }
    let main_paths = parse_nul_paths(&main_changes.stdout)?;
    let recipe_paths = recipe_relevant_paths(workspace_root, &pr_paths, recipe)?;
    let overlaps = find_path_overlaps(&recipe_paths, &main_paths);
    let check = MainCheck {
        head,
        main,
        merge_base,
        overlaps,
    };
    if !check.overlaps.is_empty() {
        return Err(Error::MergeGateRecipe(format!(
            "# PR head {}; origin/main {}; merge-base {}\nOVERLAP: {}\nVERDICT: MERGE REQUIRED (recipe paths overlap main changes)",
            check.head,
            check.main,
            check.merge_base,
            check
                .overlaps
                .iter()
                .cloned()
                .collect::<Vec<_>>()
                .join(", ")
        )));
    }
    Ok(check)
}

fn parse_nul_paths(bytes: &[u8]) -> Result<BTreeSet<String>> {
    bytes
        .split(|byte| *byte == 0)
        .filter(|path| !path.is_empty())
        .map(|path| {
            std::str::from_utf8(path)
                .map(normalize_path)
                .map_err(|error| {
                    Error::MergeGateRecipe(format!("git returned a non-UTF-8 path: {error}"))
                })
        })
        .collect()
}

#[implements("NFR-142-AC-5")]
fn recipe_relevant_paths(
    workspace_root: &Path,
    changed_paths: &[String],
    recipe: &Recipe,
) -> Result<BTreeSet<String>> {
    let mut paths = changed_paths.iter().cloned().collect::<BTreeSet<_>>();
    for package in recipe
        .selectors
        .iter()
        .map(|selector| selector.package.as_str())
    {
        paths.extend(package_footprint(package));
    }
    for selector in &recipe.selectors {
        let TestTarget::Integration(target) = &selector.target else {
            continue;
        };
        for (_, root) in integration_roots(&selector.package)
            .into_iter()
            .filter(|(name, _)| name == target)
        {
            for module in integration_module_files(workspace_root, &root)?.iter() {
                let selected = selector
                    .filter
                    .as_ref()
                    .is_none_or(|filter| module.tests.iter().any(|test| test.contains(filter)));
                if selected {
                    let path = module
                        .path
                        .strip_prefix(workspace_root)
                        .unwrap_or(&module.path)
                        .to_string_lossy()
                        .replace('\\', "/");
                    paths.insert(normalize_path(&path));
                }
            }
        }
    }
    Ok(paths)
}

#[implements("NFR-142-AC-5")]
#[ix_trace_rs::string_edge]
fn package_footprint(package: &str) -> BTreeSet<String> {
    let prefix = match package {
        "filament-spec-language" => {
            return BTreeSet::from([
                "src".to_owned(),
                "tests".to_owned(),
                "benches".to_owned(),
                "examples".to_owned(),
                "build.rs".to_owned(),
            ]);
        }
        "xtask" => "xtask",
        "fsl-probability-check" | "fsl-hybrid-test-provider" => {
            return BTreeSet::from([format!("tools/{package}")]);
        }
        _ => package,
    };
    BTreeSet::from([prefix.to_owned()])
}

#[implements("NFR-142-AC-5")]
fn paths_overlap(left: &str, right: &str) -> bool {
    left == right
        || left.starts_with(&format!("{right}/"))
        || right.starts_with(&format!("{left}/"))
}

#[implements("NFR-142-AC-5")]
fn find_path_overlaps(
    recipe_paths: &BTreeSet<String>,
    main_paths: &BTreeSet<String>,
) -> BTreeSet<String> {
    let mut overlaps = BTreeSet::new();
    for recipe_path in recipe_paths {
        for main_path in main_paths {
            if paths_overlap(recipe_path, main_path)
                || unconditional_overlap(recipe_path)
                || unconditional_overlap(main_path)
            {
                overlaps.insert(main_path.clone());
            }
        }
    }
    overlaps
}

#[implements("NFR-142-AC-5")]
#[ix_trace_rs::string_edge]
fn unconditional_overlap(path: &str) -> bool {
    matches!(
        path,
        "Cargo.toml" | "Cargo.lock" | ".cargo" | "rust-toolchain.toml"
    ) || path.ends_with("/Cargo.toml")
        || path.ends_with("/Cargo.lock")
        || path == "xtask"
        || path.starts_with("xtask/")
        || path.starts_with(".cargo/")
}

fn git_revision(
    workspace_root: &Path,
    runner: &dyn CommandRunner,
    revision: &str,
) -> Result<String> {
    let output = runner
        .run(
            workspace_root,
            OsStr::new("git"),
            &os_args(&["rev-parse", revision]),
        )
        .map_err(|error| Error::MergeGateRecipe(format!("cannot read {revision}: {error}")))?;
    if !output.success {
        return Err(Error::MergeGateRecipe(format!(
            "cannot read {revision}: {}",
            String::from_utf8_lossy(&output.stderr)
        )));
    }
    Ok(String::from_utf8_lossy(&output.stdout).trim().to_owned())
}

fn os_args(arguments: &[&str]) -> Vec<OsString> {
    arguments.iter().map(OsString::from).collect()
}

#[ix_trace_rs::string_edge]
fn ignore_attribute_changed(
    workspace_root: &Path,
    path: &str,
    runner: &dyn CommandRunner,
) -> Result<bool> {
    let mut changed = false;
    for args in [
        vec![
            "diff",
            "--no-ext-diff",
            "--unified=0",
            "origin/main...HEAD",
            "--",
            path,
        ],
        vec![
            "diff",
            "--no-ext-diff",
            "--unified=0",
            "--cached",
            "--",
            path,
        ],
        vec!["diff", "--no-ext-diff", "--unified=0", "--", path],
    ] {
        let output = runner
            .run(
                workspace_root,
                OsStr::new("git"),
                &args
                    .iter()
                    .map(|arg| OsString::from(*arg))
                    .collect::<Vec<_>>(),
            )
            .map_err(|error| {
                Error::MergeGateRecipe(format!("cannot inspect diff for {path:?}: {error}"))
            })?;
        if !output.success {
            return Err(Error::MergeGateRecipe(format!(
                "git diff failed for {path:?}: {}",
                String::from_utf8_lossy(&output.stderr)
            )));
        }
        changed |= String::from_utf8_lossy(&output.stdout).lines().any(|line| {
            (line.starts_with('+') || line.starts_with('-'))
                && !line.starts_with("+++")
                && !line.starts_with("---")
                && line.contains("#[ignore")
        });
    }
    Ok(changed)
}

fn source_module_filter(path: &str) -> Result<String> {
    module_filter(path, "/src/")
}

fn module_filter(path: &str, marker: &str) -> Result<String> {
    let (_, relative) = path
        .split_once(marker)
        .ok_or_else(|| Error::MergeGateRecipe(format!("no module path in {path:?}")))?;
    module_name_filter(relative, path)
}

#[ix_trace_rs::string_edge]
fn module_name_filter(relative: &str, path: &str) -> Result<String> {
    let mut modules = relative.split('/').map(str::to_owned).collect::<Vec<_>>();
    let Some(file) = modules.pop() else {
        return Err(Error::MergeGateRecipe(format!(
            "no module file in {path:?}"
        )));
    };
    if file == "mod.rs" {
        if modules.is_empty() {
            return Err(Error::MergeGateRecipe(format!(
                "crate-root module {path:?} needs an explicit named test area"
            )));
        }
    } else if let Some(stem) = file.strip_suffix(".rs") {
        if stem == "lib" || stem == "main" {
            return Err(Error::MergeGateRecipe(format!(
                "crate-root module {path:?} needs an explicit named test area"
            )));
        }
        modules.push(stem.to_owned());
    } else {
        return Err(Error::MergeGateRecipe(format!(
            "changed path {path:?} is not a Rust module"
        )));
    }
    if modules.is_empty() {
        return Err(Error::MergeGateRecipe(format!(
            "changed path {path:?} does not identify a test module"
        )));
    }
    Ok(format!("{}::", modules.join("::")))
}

/// Append the path below `modules` of every `#[test]` function in `items`
/// and their inline modules to `names`.
#[implements("FR-356-AC-10")]
fn collect_test_names(items: &[syn::Item], modules: &mut Vec<String>, names: &mut Vec<String>) {
    struct Tests<'m, 'n> {
        modules: &'m mut Vec<String>,
        names: &'n mut Vec<String>,
    }
    impl<'a> arch_lint::walk::ModuleItems<'a> for Tests<'_, '_> {
        #[ix_trace_rs::string_edge]
        fn item(&mut self, item: &'a syn::Item) {
            if let syn::Item::Fn(function) = item {
                if function.attrs.iter().any(|attribute| {
                    attribute
                        .path()
                        .segments
                        .last()
                        .is_some_and(|segment| segment.ident == "test")
                }) {
                    let mut path = self.modules.clone();
                    path.push(function.sig.ident.to_string());
                    self.names.push(path.join("::"));
                }
            }
        }

        fn module(&mut self, module: &'a syn::ItemMod) -> bool {
            if module.content.is_none() {
                return false;
            }
            self.modules.push(module.ident.to_string());
            true
        }

        fn exit_module(&mut self, _: &'a syn::ItemMod) {
            self.modules.pop();
        }
    }
    arch_lint::walk::module_items(items, &mut Tests { modules, names });
}

#[implements("NFR-142-AC-9")]
#[ix_trace_rs::string_edge]
fn build_test_binaries(
    workspace_root: &Path,
    selectors: &[TestSelector],
    runner: &dyn CommandRunner,
) -> Result<BTreeMap<(String, TestTarget), PathBuf>> {
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| OsString::from("cargo"));
    let packages = selectors
        .iter()
        .map(|selector| selector.package.as_str())
        .collect::<BTreeSet<_>>();
    let mut binaries = BTreeMap::new();
    for package in packages {
        let started = Instant::now();
        let package_selectors = selectors
            .iter()
            .filter(|selector| selector.package == package)
            .collect::<Vec<_>>();
        let mut arguments = vec![
            OsString::from("test"),
            OsString::from("--locked"),
            OsString::from("-p"),
            OsString::from(package),
        ];
        let targets = package_selectors
            .iter()
            .map(|selector| selector.target.clone())
            .collect::<BTreeSet<_>>();
        for target in targets {
            match target {
                TestTarget::Library => arguments.push(OsString::from("--lib")),
                TestTarget::Integration(name) => {
                    arguments.push(OsString::from("--test"));
                    arguments.push(OsString::from(name));
                }
            }
        }
        let features = package_selectors
            .iter()
            .flat_map(|selector| selector.features.iter())
            .collect::<BTreeSet<_>>();
        if !features.is_empty() {
            arguments.extend([
                OsString::from("--features"),
                OsString::from(
                    features
                        .into_iter()
                        .map(String::as_str)
                        .collect::<Vec<_>>()
                        .join(","),
                ),
            ]);
        }
        if package == "fsl-semantics"
            && package_selectors
                .iter()
                .any(|selector| matches!(selector.target, TestTarget::Integration(_)))
        {
            arguments.extend([OsString::from("--features"), OsString::from("test-support")]);
        }
        arguments.extend([
            OsString::from("--no-run"),
            OsString::from("--message-format=json"),
        ]);
        let output = runner
            .run(workspace_root, &cargo, &arguments)
            .map_err(|error| {
                Error::MergeGateRecipe(format!("cannot build test binaries for {package}: {error}"))
            })?;
        if !output.success {
            return Err(Error::MergeGateRecipe(format!(
                "test-binary build failed for {package}: {}{}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            )));
        }
        for line in output.stdout.split(|byte| *byte == b'\n') {
            let Ok(message) = serde_json::from_slice::<serde_json::Value>(line) else {
                continue;
            };
            if message.get("reason").and_then(|value| value.as_str()) != Some("compiler-artifact") {
                continue;
            }
            let Some(target) = message.get("target") else {
                continue;
            };
            if target.get("test").and_then(|value| value.as_bool()) != Some(true) {
                continue;
            }
            let Some(executable) = message.get("executable").and_then(|value| value.as_str())
            else {
                continue;
            };
            let Some(name) = target.get("name").and_then(|value| value.as_str()) else {
                continue;
            };
            let kinds = target
                .get("kind")
                .and_then(|value| value.as_array())
                .into_iter()
                .flatten()
                .filter_map(|value| value.as_str())
                .collect::<BTreeSet<_>>();
            let key = if kinds.contains("lib") || kinds.contains("proc-macro") {
                Some((package.to_owned(), TestTarget::Library))
            } else if kinds.contains("test") {
                Some((package.to_owned(), TestTarget::Integration(name.to_owned())))
            } else {
                None
            };
            if let Some(key) = key {
                if package_selectors
                    .iter()
                    .any(|selector| (selector.package.clone(), selector.target.clone()) == key)
                {
                    binaries.insert(key, PathBuf::from(executable));
                }
            }
        }
        eprintln!(
            "merge-gate-recipe preflight: built {} test target(s) for {package} in {:.2}s",
            binaries
                .keys()
                .filter(|(candidate, _)| candidate == package)
                .count(),
            started.elapsed().as_secs_f64()
        );
        for selector in &package_selectors {
            if !binaries.contains_key(&(package.to_owned(), selector.target.clone())) {
                return Err(Error::MergeGateRecipe(format!(
                    "test binary not found for {:?}",
                    selector.display()
                )));
            }
        }
    }
    Ok(binaries)
}

#[implements("NFR-142-AC-9")]
fn preflight(
    workspace_root: &Path,
    selector: &TestSelector,
    executable: &Path,
    runner: &dyn CommandRunner,
) -> Result<usize> {
    let started = Instant::now();
    let list_arguments = selector.list_arguments(false);
    let output = runner
        .run(workspace_root, executable.as_os_str(), &list_arguments)
        .map_err(|error| {
            Error::MergeGateRecipe(format!(
                "cannot list tests for {:?}: {error}",
                selector.display()
            ))
        })?;
    if !output.success {
        return Err(Error::MergeGateRecipe(format!(
            "test-filter preflight failed for {:?}: {}{}",
            selector.display(),
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )));
    }
    let ignored_arguments = selector.list_arguments(true);
    let ignored = runner
        .run(workspace_root, executable.as_os_str(), &ignored_arguments)
        .map_err(|error| {
            Error::MergeGateRecipe(format!(
                "cannot list ignored tests for {:?}: {error}",
                selector.display()
            ))
        })?;
    if !ignored.success {
        return Err(Error::MergeGateRecipe(format!(
            "ignored-test preflight failed for {:?}: {}{}",
            selector.display(),
            String::from_utf8_lossy(&ignored.stdout),
            String::from_utf8_lossy(&ignored.stderr)
        )));
    }
    eprintln!(
        "merge-gate-recipe preflight: listed {:?} in {:.2}s",
        selector.display(),
        started.elapsed().as_secs_f64()
    );
    let selected = listed_test_names(&output.stdout);
    let ignored = listed_test_names(&ignored.stdout);
    Ok(selected.difference(&ignored).count())
}

fn listed_test_names(output: &[u8]) -> BTreeSet<String> {
    String::from_utf8_lossy(output)
        .lines()
        .filter_map(|line| line.strip_suffix(": test"))
        .map(str::to_owned)
        .collect()
}

#[cfg(test)]
mod tests;
