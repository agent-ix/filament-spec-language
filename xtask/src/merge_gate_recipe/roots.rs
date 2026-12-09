// SPDX-License-Identifier: AGPL-3.0-or-later
//! The integration-test binaries of the crates whose tests are split by area:
//! each binary name with the crate root that defines it.

pub(super) const EVAL_IT_ROOTS: &[(&str, &str)] = &[
    ("it", "fsl-eval/tests/it/main.rs"),
    ("it_qualification", "fsl-eval/tests/it/qualification.rs"),
    ("it_temporal", "fsl-eval/tests/it/temporal.rs"),
    ("it_model", "fsl-eval/tests/it/model.rs"),
    ("it_protocol", "fsl-eval/tests/it/protocol.rs"),
];
pub(super) const SEMANTICS_IT_ROOTS: &[(&str, &str)] = &[
    ("it", "fsl-semantics/tests/it/main.rs"),
    ("it_temporal", "fsl-semantics/tests/it/temporal.rs"),
    ("it_model", "fsl-semantics/tests/it/model.rs"),
    (
        "it_model_dispatch",
        "fsl-semantics/tests/it/model_dispatch.rs",
    ),
];
pub(super) const ANALYZE_IT_ROOTS: &[(&str, &str)] = &[
    ("it", "fsl-analyze/tests/it/main.rs"),
    ("it_package", "fsl-analyze/tests/it/package_binary.rs"),
    ("it_oracle", "fsl-analyze/tests/it/oracle_binary.rs"),
    (
        "it_monitor_protocol",
        "fsl-analyze/tests/it/monitor_protocol.rs",
    ),
    ("it_probabilistic", "fsl-analyze/tests/it/probabilistic.rs"),
    (
        "it_statistical",
        "fsl-analyze/tests/it/statistical_binary.rs",
    ),
    ("it_hyper", "fsl-analyze/tests/it/hyper_binary.rs"),
    (
        "it_model_check",
        "fsl-analyze/tests/it/model_check_binary.rs",
    ),
    (
        "it_state_graph",
        "fsl-analyze/tests/it/state_graph_binary.rs",
    ),
    ("it_timed", "fsl-analyze/tests/it/timed_binary.rs"),
    ("it_zone", "fsl-analyze/tests/it/zone_binary.rs"),
    ("it_protocol", "fsl-analyze/tests/it/protocol_binary.rs"),
    ("it_refinement", "fsl-analyze/tests/it/refinement.rs"),
    (
        "it_refinement_cx1",
        "fsl-analyze/tests/it_refinement_cx1.rs",
    ),
];
pub(super) const ROOT_IT_ROOTS: &[(&str, &str)] = &[
    ("it", "tests/it/main.rs"),
    ("it_request", "tests/it/request_binary.rs"),
    ("it_handoff", "tests/it/handoff_binary.rs"),
];
pub(super) const COMMAND_IT_ROOTS: &[(&str, &str)] = &[
    ("it", "fsl-command/tests/it/main.rs"),
    ("it_run", "fsl-command/tests/it/run_binary.rs"),
    ("it_export", "fsl-command/tests/it/export_binary.rs"),
];
