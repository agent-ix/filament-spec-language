// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL workspace source roots shared by static source guards.

use std::{
    cell::RefCell,
    collections::HashMap,
    fs,
    path::{Path, PathBuf},
    rc::Rc,
    sync::{Arc, OnceLock},
};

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
        "fsl-semantics-library/src",
        "fsl-semantics-check/src",
        "fsl-model-intake/src",
        "fsl-qualification/src",
        "fsl-package/src",
        "fsl-eval/src",
        "fsl-route/src",
        "fsl-replay/src",
        "fsl-replay-base/src",
        "fsl-replay-spine/src",
        "fsl-replay-certificate-check/src",
        "fsl-replay-engine/src",
        "fsl-replay-clause/src",
        "fsl-replay-settle/src",
        "fsl-replay-outcome/src",
        "fsl-replay-planner/src",
        "fsl-analyze/src",
        "fsl-definitional-reference/src",
        "fsl-hybrid-reference/src",
        "fsl-inspect/src",
        "fsl-jit/src",
        "fsl-plan/src",
        "fsl-bench/src",
        "fsl-conformance/src",
        "fsl-proptest-policy/src",
        "fsl-certificate-mutation/src",
        "fsl-string-edge/src",
        "fsl-eval-kernel/src",
        "fsl-semantics-model/src",
        "fsl-semantics-value/src",
        "fsl-package-base/src",
        "fsl-package-read/src",
        "fsl-package-write/src",
        "fsl-engine-arms/src",
        "fsl-engine-mutation/src",
        "fsl-engine-explicit/src",
        "fsl-engine-kernel/src",
        "fsl-engine-plan/src",
        "fsl-engine-probabilistic/src",
        "fsl-engine-protocol/src",
        "fsl-engine-statistical/src",
        "fsl-engine-zone/src",
        "fsl-monitor/src",
        "fsl-export/src",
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
    if let Some(index) = active_index(workspace_root) {
        let root = index.root.join(relative_root);
        if !root.is_dir() {
            return Err(Error::new(
                crate::error::Code::Io,
                format!("source root does not exist: {}", root.display()),
            ));
        }
        return Ok(index
            .files
            .iter()
            .filter(|path| path.starts_with(&root))
            .filter(|path| {
                !path
                    .strip_prefix(&root)
                    .unwrap_or(path)
                    .components()
                    .any(|part| part.as_os_str() == "tests")
            })
            .map(|path| relative_to(&index.root, path))
            .collect());
    }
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
pub fn parse_file(workspace_root: &Path, relative: &str) -> Result<Rc<syn::File>> {
    if let Some(index) = active_index(workspace_root) {
        return index
            .entry(relative)
            .ok_or_else(|| {
                Error::new(
                    crate::error::Code::Io,
                    format!("source file is absent from the shared walk: {relative}"),
                )
            })?
            .syntax()
            .map_err(|error| Error::source_parse(&workspace_root.join(relative), error));
    }
    let path = workspace_root.join(relative);
    let source = std::fs::read_to_string(&path).map_err(|error| Error::io(&path, error))?;
    syn::parse_file(&source)
        .map(Rc::new)
        .map_err(|error| Error::source_parse(&path, error))
}

struct SourceEntry {
    text: OnceLock<std::result::Result<Arc<str>, String>>,
    syntax: OnceLock<std::result::Result<Rc<syn::File>, Arc<syn::Error>>>,
    path: PathBuf,
}

impl SourceEntry {
    fn text(&self) -> std::result::Result<Arc<str>, String> {
        self.text
            .get_or_init(|| {
                fs::read_to_string(&self.path)
                    .map(Arc::<str>::from)
                    .map_err(|error| error.to_string())
            })
            .clone()
    }

    fn syntax(&self) -> std::result::Result<Rc<syn::File>, Arc<syn::Error>> {
        self.syntax
            .get_or_init(|| {
                self.text()
                    .map_err(|error| {
                        Arc::new(syn::Error::new(proc_macro2::Span::call_site(), error))
                    })
                    .and_then(|text| syn::parse_file(&text).map(Rc::new).map_err(Arc::new))
            })
            .clone()
    }
}

/// Immutable file walk and lazy source cache for one consolidated guard run.
pub struct SourceIndex {
    root: PathBuf,
    files: Vec<PathBuf>,
    entries: HashMap<PathBuf, Rc<SourceEntry>>,
}

impl SourceIndex {
    fn new(workspace_root: &Path) -> Result<Rc<Self>> {
        let root = absolute(workspace_root).map_err(|error| Error::io(workspace_root, error))?;
        let files = crate::walk::rs_files(&root, |path, kind| match kind {
            crate::walk::Kind::Dir => !path.file_name().is_some_and(|name| {
                name.to_str()
                    .is_some_and(|name| name == ".git" || name == "target" || name.starts_with('.'))
            }),
            crate::walk::Kind::File => crate::walk::is_rs(path),
            crate::walk::Kind::Symlink => false,
        })
        .map_err(|error| Error::io(&error.path, error.source))?;
        let entries = files
            .iter()
            .cloned()
            .map(|path| {
                (
                    path.clone(),
                    Rc::new(SourceEntry {
                        text: OnceLock::new(),
                        syntax: OnceLock::new(),
                        path,
                    }),
                )
            })
            .collect();
        Ok(Rc::new(Self {
            root,
            files,
            entries,
        }))
    }

    fn entry(&self, path: &str) -> Option<&Rc<SourceEntry>> {
        self.entries.get(&absolute(&self.root.join(path)).ok()?)
    }

    fn paths_under(&self, root: &Path) -> Vec<PathBuf> {
        let root = absolute(root).unwrap_or_else(|_| root.to_path_buf());
        self.files
            .iter()
            .filter(|path| path.starts_with(&root))
            .cloned()
            .collect()
    }
}

thread_local! {
    static ACTIVE_INDEX: RefCell<Option<Rc<SourceIndex>>> = const { RefCell::new(None) };
}

/// One repository-wide Rust-file walk shared by every source guard in a
/// consolidated invocation. Parsed files and source text are memoized so a
/// given file is read and parsed at most once in that invocation.
pub fn with_shared_walk<T>(
    workspace_root: &Path,
    f: impl FnOnce(Rc<SourceIndex>) -> T,
) -> Result<T> {
    let index = build_index(workspace_root)?;
    Ok(ACTIVE_INDEX.with(|active| {
        let prior = active.replace(Some(Rc::clone(&index)));
        let result = f(Rc::clone(&index));
        active.replace(prior);
        result
    }))
}

/// Build the shared Rust source walk for one consolidated invocation.
pub fn build_index(workspace_root: &Path) -> Result<Rc<SourceIndex>> {
    SourceIndex::new(workspace_root)
}

/// Install an already-built shared source walk on the current thread.
pub fn with_index<T>(index: Rc<SourceIndex>, f: impl FnOnce() -> T) -> T {
    ACTIVE_INDEX.with(|active| {
        let prior = active.replace(Some(index));
        let result = f();
        active.replace(prior);
        result
    })
}

/// Whether this thread has the shared source snapshot for `workspace_root`.
pub fn has_shared_index(workspace_root: &Path) -> bool {
    active_index(workspace_root).is_some()
}

/// The Rust source paths collected by the active consolidated invocation.
pub fn shared_paths_under(root: &Path) -> Option<Vec<PathBuf>> {
    active_index(root).map(|index| index.paths_under(root))
}

/// Read a path from the active source snapshot when present.
pub fn shared_text_path(path: &Path) -> Option<Result<Arc<str>>> {
    let index = ACTIVE_INDEX.with(|active| active.borrow().as_ref().cloned())?;
    let path = absolute(path).ok()?;
    let entry = index.entries.get(&path)?;
    Some(entry.text().map_err(|error| {
        Error::new(
            crate::error::Code::Io,
            format!("{error} ({})", entry.path.display()),
        )
    }))
}

/// Parse a path from the active source snapshot when present.
pub fn shared_syntax_path(path: &Path) -> Option<Result<Rc<syn::File>>> {
    let index = ACTIVE_INDEX.with(|active| active.borrow().as_ref().cloned())?;
    let path = absolute(path).ok()?;
    let entry = index.entries.get(&path)?;
    Some(
        entry
            .syntax()
            .map_err(|error| Error::source_parse(&entry.path, error)),
    )
}

/// Read one source file from the active snapshot when present.
pub fn shared_text(workspace_root: &Path, relative: &str) -> Option<Result<Arc<str>>> {
    active_index(workspace_root).map(|index| {
        let entry = index.entry(relative).ok_or_else(|| {
            Error::new(
                crate::error::Code::Io,
                format!("source file is absent from the shared walk: {relative}"),
            )
        })?;
        entry.text().map_err(|error| {
            Error::new(
                crate::error::Code::Io,
                format!("{error} ({})", entry.path.display()),
            )
        })
    })
}

/// Parse one source file from the active snapshot when present.
pub fn shared_syntax(workspace_root: &Path, relative: &str) -> Option<Result<Rc<syn::File>>> {
    active_index(workspace_root).map(|index| {
        let entry = index.entry(relative).ok_or_else(|| {
            Error::new(
                crate::error::Code::Io,
                format!("source file is absent from the shared walk: {relative}"),
            )
        })?;
        entry
            .syntax()
            .map_err(|error| Error::source_parse(&entry.path, error))
    })
}

fn active_index(workspace_root: &Path) -> Option<Rc<SourceIndex>> {
    let requested = absolute(workspace_root).ok()?;
    ACTIVE_INDEX.with(|active| {
        active
            .borrow()
            .as_ref()
            .filter(|index| index.root == requested)
            .cloned()
    })
}

fn absolute(path: &Path) -> std::io::Result<PathBuf> {
    if path.is_absolute() {
        Ok(path.to_path_buf())
    } else {
        Ok(std::env::current_dir()?.join(path))
    }
}

fn relative_to(root: &Path, path: &Path) -> String {
    path.strip_prefix(root)
        .unwrap_or(path)
        .to_string_lossy()
        .replace('\\', "/")
}
