// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL workspace source roots shared by static source guards.

use std::path::Path;
use std::path::PathBuf;

use ix_trace_rs::implements;

use crate::{
    error::{Error, Result},
    walk::{self, Kind},
};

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

/// Every non-test Rust source file under a workspace-relative source root.
pub fn source_files(workspace_root: &Path, relative_root: &str) -> Result<Vec<String>> {
    let root = workspace_root.join(relative_root);
    let files = walk::rs_files(&root, |path, kind| match kind {
        Kind::Dir => !path
            .file_name()
            .is_some_and(|name| matches!(name.to_str(), Some("tests" | "target" | ".git"))),
        Kind::File => walk::is_rs(path),
        Kind::Symlink => false,
    })
    .map_err(|error| Error::io(&error.path, error.source))?;
    Ok(files
        .into_iter()
        .map(|path| {
            path.strip_prefix(workspace_root)
                .unwrap_or(&path)
                .to_string_lossy()
                .replace('\\', "/")
        })
        .collect())
}

/// Read and parse one workspace-relative Rust source file.
pub fn parse_file(workspace_root: &Path, relative: &str) -> Result<syn::File> {
    let path = workspace_root.join(relative);
    let source = std::fs::read_to_string(&path).map_err(|error| Error::io(&path, error))?;
    syn::parse_file(&source).map_err(|error| Error::source_parse(&path, error))
}
