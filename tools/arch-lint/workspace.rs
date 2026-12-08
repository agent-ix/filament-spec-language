// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL workspace source roots shared by static source guards.

use std::path::PathBuf;

use ix_trace_rs::implements;

/// Every source root the FSL source guards cover, relative to the workspace.
#[implements("FR-064-AC-11")]
pub fn crate_roots() -> Vec<PathBuf> {
    [
        "src",
        "xtask/src",
        "fsl-foundation/src",
        "fsl-cst/src",
        "fsl-command/src",
        "tools/fsl-probability-check/src",
        "tools/fsl-hybrid-test-provider/src",
        "tools/qsl3300-drop-profile/src",
        "fsl-source/src",
        "fsl-forms/src",
        "fsl-semantics/src",
        "fsl-model-intake/src",
        "fsl-package/src",
        "fsl-eval/src",
        "fsl-route/src",
        "fsl-replay/src",
        "fsl-analyze/src",
        "fsl-definitional-reference/src",
        "fsl-hybrid-reference/src",
        "fsl-inspect/src",
        "fsl-jit/src",
        "fsl-bench/src",
        "fsl-conformance/src",
        "fsl-proptest-policy/src",
        "fsl-certificate-mutation/src",
        "fsl-string-edge/src",
        "tests/fixtures/checked-closure-consumer/src",
        "tests/fixtures/hyper-query-consumer/src",
        "tests/fixtures/facade-contract-consumer/src",
        "tests/fixtures/smt-proof-consumer/src",
    ]
    .into_iter()
    .map(PathBuf::from)
    .collect()
}
