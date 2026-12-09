// SPDX-License-Identifier: AGPL-3.0-or-later
//! The rlibs of the running test's own build, for compile-fail probes that
//! call `rustc` directly.

use std::path::{Path, PathBuf};

/// Every directory of the profile this test was built under that holds
/// compiled dependencies: `deps/`, and each `build/<package>/<hash>/out/` of
/// Cargo's per-unit build-directory layout.
pub(crate) fn dependency_dirs() -> Vec<PathBuf> {
    let exe = std::env::current_exe().expect("test executable path");
    let profile = exe
        .ancestors()
        .find(|dir| dir.join("build").is_dir() || dir.join("deps").is_dir())
        .expect("the test executable lies under a Cargo profile directory")
        .to_owned();
    let mut dirs = Vec::new();
    let deps = profile.join("deps");
    if deps.is_dir() {
        dirs.push(deps);
    }
    for package in read_dirs(&profile.join("build")) {
        for unit in read_dirs(&package) {
            let out = unit.join("out");
            if out.is_dir() {
                dirs.push(out);
            }
        }
    }
    dirs
}

fn read_dirs(dir: &Path) -> Vec<PathBuf> {
    std::fs::read_dir(dir)
        .map(|entries| {
            entries
                .filter_map(Result::ok)
                .map(|entry| entry.path())
                .filter(|path| path.is_dir())
                .collect()
        })
        .unwrap_or_default()
}

/// The most recently built `lib<crate_name>-*.rlib` among `dirs`.
pub(crate) fn newest_rlib(dirs: &[PathBuf], crate_name: &str) -> PathBuf {
    let prefix = format!("lib{crate_name}-");
    dirs.iter()
        .flat_map(|dir| std::fs::read_dir(dir).into_iter().flatten())
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .filter(|path| {
            path.file_name()
                .and_then(|name| name.to_str())
                .is_some_and(|name| name.starts_with(&prefix) && name.ends_with(".rlib"))
        })
        .max_by_key(|path| {
            std::fs::metadata(path)
                .and_then(|metadata| metadata.modified())
                .ok()
        })
        .unwrap_or_else(|| panic!("the test build contains a {crate_name} rlib"))
}

/// `rustc`'s `-L dependency=<dir>` arguments for every directory of `dirs`.
pub(crate) fn search_arguments(dirs: &[PathBuf]) -> impl Iterator<Item = String> + '_ {
    dirs.iter()
        .flat_map(|dir| ["-L".to_owned(), format!("dependency={}", dir.display())])
}
