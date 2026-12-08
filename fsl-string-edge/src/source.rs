// SPDX-License-Identifier: AGPL-3.0-or-later
//! Resolving a request's base directory and crate roots, and reading each
//! root's production Rust source (FR-064 "Inputs" and "Reusable consumer
//! interface").
use std::fs;
use std::ops::ControlFlow;
use std::path::{Path, PathBuf};

use filament_walk::Children;
use ix_trace_rs::{implements, string_edge};

use crate::detector::has_cfg_test;
use crate::error::{Error, Result};

/// The base directory, resolved: it exists, is a directory, and has no link
/// in its own path.
pub(crate) fn resolve_base(base_dir: &Path) -> Result<PathBuf> {
    let base = fs::canonicalize(base_dir).map_err(|source| Error::BaseDirectory {
        path: base_dir.to_path_buf(),
        source,
    })?;
    if !base.is_dir() {
        return Err(Error::BaseNotDirectory {
            path: base_dir.to_path_buf(),
        });
    }
    Ok(base)
}

/// Each root, resolved against `base` (a relative root is relative to the
/// base; an absolute one is taken as is): a directory inside `base`, not
/// named twice and not inside another root.
pub(crate) fn resolve_roots(base: &Path, roots: &[PathBuf]) -> Result<Vec<PathBuf>> {
    if roots.is_empty() {
        return Err(Error::NoCrateRoots);
    }
    let mut resolved: Vec<(PathBuf, &PathBuf)> = Vec::new();
    for root in roots {
        let canonical =
            fs::canonicalize(base.join(root)).map_err(|source| Error::RootUnresolved {
                path: root.clone(),
                source,
            })?;
        if !canonical.is_dir() {
            return Err(Error::RootNotDirectory { path: root.clone() });
        }
        if !canonical.starts_with(base) {
            return Err(Error::RootOutsideBase { path: root.clone() });
        }
        for (earlier, _) in &resolved {
            if *earlier == canonical {
                return Err(Error::RootDuplicate { path: root.clone() });
            }
            if canonical.starts_with(earlier) {
                return Err(Error::RootOverlap {
                    outer: earlier.clone(),
                    inner: canonical,
                });
            }
            if earlier.starts_with(&canonical) {
                return Err(Error::RootOverlap {
                    outer: canonical,
                    inner: earlier.clone(),
                });
            }
        }
        resolved.push((canonical, root));
    }
    Ok(resolved
        .into_iter()
        .map(|(canonical, _)| canonical)
        .collect())
}

/// The parsed production source of one resolved root: every `.rs` file under
/// it that is not test code, as `(base-relative name in / form, syntax)`,
/// sorted by name.
pub(crate) fn load_root(
    base: &Path,
    root: &Path,
    roots: &[PathBuf],
) -> Result<Vec<(String, syn::File)>> {
    let mut relative_files = Vec::new();
    walk(base, roots, root, root, &mut relative_files)?;
    relative_files.sort();
    let mut parsed = Vec::with_capacity(relative_files.len());
    for relative in relative_files {
        let full_path = base.join(&relative);
        let source = fs::read_to_string(&full_path).map_err(|source| Error::Read {
            path: full_path.clone(),
            source,
        })?;
        let file = syn::parse_file(&source).map_err(|source| Error::Parse {
            path: full_path,
            source,
        })?;
        parsed.push((relative, file));
    }
    let excluded = cfg_test_module_paths(&parsed);
    parsed.retain(|(name, _)| {
        !excluded
            .iter()
            .any(|test_path| Path::new(name).starts_with(test_path))
    });
    if parsed.is_empty() {
        return Err(Error::NoProductionSources {
            path: root.to_path_buf(),
        });
    }
    Ok(parsed)
}

/// Collects the `.rs` files below `dir` (skipping any directory named
/// `tests`) as base-relative names, spelled through any
/// directory link the walk followed. `resolved_dir` is `dir` with its links
/// resolved, as is every `ancestors` entry; a link that leaves `base` or
/// leads back into an ancestor is an error, so the walk never follows a
/// cycle. Each directory is read in full before its entries are walked, in
/// the order the directory lists them.
#[implements("FR-356-AC-10")]
fn walk(
    base: &Path,
    roots: &[PathBuf],
    dir: &Path,
    resolved_dir: &Path,
    files: &mut Vec<String>,
) -> Result<()> {
    let mut sources = Sources {
        base,
        roots,
        ancestors: Vec::new(),
        files,
    };
    match filament_walk::walk(
        &mut sources,
        SourceDir::Dir {
            dir: dir.to_path_buf(),
            resolved_dir: resolved_dir.to_path_buf(),
        },
    ) {
        ControlFlow::Continue(()) => Ok(()),
        ControlFlow::Break(error) => Err(error),
    }
}

/// One step of [`walk`]: read a directory, or continue its entries.
enum SourceDir {
    Dir {
        dir: PathBuf,
        resolved_dir: PathBuf,
    },
    Entries {
        entries: std::vec::IntoIter<std::io::Result<fs::DirEntry>>,
        dir: PathBuf,
        resolved_dir: PathBuf,
    },
}

struct Sources<'a> {
    base: &'a Path,
    roots: &'a [PathBuf],
    /// The resolved directories open on the walk's current path.
    ancestors: Vec<PathBuf>,
    files: &'a mut Vec<String>,
}

impl Sources<'_> {
    /// Walk `entries` of `dir` up to the next directory to descend. A
    /// filesystem-walk edge: converts directory-entry names into an
    /// include/exclude decision, not a family dispatch.
    #[string_edge]
    fn entries(
        &mut self,
        mut entries: std::vec::IntoIter<std::io::Result<fs::DirEntry>>,
        dir: PathBuf,
        resolved_dir: PathBuf,
        children: &mut Children<'_, SourceDir>,
    ) -> ControlFlow<Error> {
        while let Some(entry) = entries.next() {
            let entry = match entry {
                Ok(entry) => entry,
                Err(source) => return ControlFlow::Break(Error::Read { path: dir, source }),
            };
            let path = entry.path();
            let name = entry.file_name();
            let name = name.to_string_lossy();
            let metadata = match fs::symlink_metadata(&path) {
                Ok(metadata) => metadata,
                Err(source) => return ControlFlow::Break(Error::Read { path, source }),
            };
            let is_rust = path.extension().is_some_and(|extension| extension == "rs");
            let (is_dir, resolved) = if metadata.is_symlink() {
                match fs::canonicalize(&path) {
                    Ok(target) => {
                        if !target.starts_with(self.base) {
                            return ControlFlow::Break(Error::LinkEscapesBase { path });
                        }
                        // The target's source is already scanned under its own
                        // root (or the target holds a selected root); following the link would report it twice.
                        if self
                            .roots
                            .iter()
                            .any(|root| target.starts_with(root) || root.starts_with(&target))
                            && !self.ancestors.contains(&target)
                        {
                            return ControlFlow::Break(Error::LinkIntoRoot { path });
                        }
                        (target.is_dir(), Some(target))
                    }
                    // A dangling link to a non-Rust name selects no source.
                    Err(_) if !is_rust => continue,
                    Err(source) => return ControlFlow::Break(Error::Read { path, source }),
                }
            } else {
                (metadata.is_dir(), None)
            };
            if is_dir {
                if name == "tests" {
                    continue;
                }
                let resolved_child = resolved.unwrap_or_else(|| resolved_dir.join(&*name));
                if self.ancestors.contains(&resolved_child) {
                    return ControlFlow::Break(Error::LinkCycle { path });
                }
                children.push(SourceDir::Dir {
                    dir: path,
                    resolved_dir: resolved_child,
                });
                children.push(SourceDir::Entries {
                    entries,
                    dir,
                    resolved_dir,
                });
                return ControlFlow::Continue(());
            } else if is_rust {
                self.files.push(relative_name(self.base, &path));
            }
        }
        ControlFlow::Continue(())
    }
}

impl filament_walk::Walk for Sources<'_> {
    type Node = SourceDir;
    /// Whether the node opened a directory.
    type Frame = bool;
    type Stop = Error;

    fn enter(
        &mut self,
        node: SourceDir,
        children: &mut Children<'_, SourceDir>,
    ) -> ControlFlow<Error, bool> {
        match node {
            SourceDir::Dir { dir, resolved_dir } => {
                let entries = match fs::read_dir(&dir) {
                    Ok(entries) => entries.collect::<Vec<_>>(),
                    Err(source) => return ControlFlow::Break(Error::Read { path: dir, source }),
                };
                self.ancestors.push(resolved_dir.clone());
                self.entries(entries.into_iter(), dir, resolved_dir, children)?;
                ControlFlow::Continue(true)
            }
            SourceDir::Entries {
                entries,
                dir,
                resolved_dir,
            } => {
                self.entries(entries, dir, resolved_dir, children)?;
                ControlFlow::Continue(false)
            }
        }
    }

    fn exit(&mut self, opened: bool) -> ControlFlow<Error> {
        if opened {
            self.ancestors.pop();
        }
        ControlFlow::Continue(())
    }
}

/// `path` (which lies under `base`) as a base-relative name with `/`
/// separators.
fn relative_name(base: &Path, path: &Path) -> String {
    path.strip_prefix(base)
        .unwrap_or(path)
        .components()
        .map(|component| component.as_os_str().to_string_lossy())
        .collect::<Vec<_>>()
        .join("/")
}

/// The paths of every `#[cfg(test)] mod name;` file module declared by one
/// of `files` (FR-064 "excludes test code"): `<dir>/name.rs` (and its
/// `<dir>/name/` children) or `<dir>/name/mod.rs`'s directory. `<dir>` is
/// the declaring file's directory for `mod.rs`/`lib.rs`/`main.rs`, else the
/// directory named after the declaring file.
pub(crate) fn exclude_test_files(parsed: &mut Vec<(String, syn::File)>) {
    let excluded = cfg_test_module_paths(parsed);
    parsed.retain(|(name, _)| {
        !excluded
            .iter()
            .any(|test_path| Path::new(name).starts_with(test_path))
    });
}

fn cfg_test_module_paths(files: &[(String, syn::File)]) -> Vec<PathBuf> {
    let mut excluded = Vec::new();
    for (name, parsed) in files {
        let declared: Vec<String> = parsed
            .items
            .iter()
            .filter_map(|item| match item {
                syn::Item::Mod(module)
                    if module.content.is_none() && has_cfg_test(&module.attrs) =>
                {
                    Some(module.ident.to_string())
                }
                _ => None,
            })
            .collect();
        if declared.is_empty() {
            continue;
        }
        let relative = Path::new(name);
        let parent = relative.parent().unwrap_or_else(|| Path::new(""));
        let stem = relative.file_stem().map(PathBuf::from).unwrap_or_default();
        let base = if is_module_root_stem(&stem) {
            parent.to_path_buf()
        } else {
            parent.join(&stem)
        };
        for name in declared {
            excluded.push(base.join(format!("{name}.rs")));
            excluded.push(base.join(&name));
        }
    }
    excluded
}

/// `mod.rs`, `lib.rs` and `main.rs` own their own directory; any other file
/// `foo.rs` owns `foo/`. A filesystem-name edge, not a family dispatch.
#[string_edge]
fn is_module_root_stem(stem: &Path) -> bool {
    matches!(stem.to_str(), Some("mod" | "lib" | "main"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    /// The host's `PATH_MAX`, terminating NUL included: 1,024 bytes on
    /// macOS, iOS and the BSDs, 4,096 bytes elsewhere.
    const PATH_MAX: usize = if cfg!(any(
        target_os = "macos",
        target_os = "ios",
        target_os = "freebsd",
        target_os = "netbsd",
        target_os = "openbsd",
        target_os = "dragonfly"
    )) {
        1_024
    } else {
        4_096
    };

    /// Bytes kept free below `PATH_MAX`, for a symbolic link the host
    /// resolves inside the base (macOS `/var` to `/private/var`).
    const PATH_MARGIN: usize = 64;

    /// The fewest levels a directory-chain test accepts. Fewer would not
    /// tell an iterative walk from a recursive one, so the test fails
    /// instead of shrinking the chain.
    const MIN_DIRECTORY_LEVELS: usize = 300;

    /// Stack bytes allowed per directory level. A recursive walk's frame
    /// holds at least a `PathBuf`, a `ReadDir` handle and its return state,
    /// over 100 bytes, so it overflows a stack of 42 bytes per level.
    const STACK_BYTES_PER_LEVEL: usize = 42;

    /// The deepest `a/…/a/leaf.rs` chain whose path, below a base of
    /// `base_len` bytes, stays `PATH_MARGIN` bytes under `path_max`: two
    /// bytes per `/a` level.
    fn directory_levels(path_max: usize, base_len: usize) -> usize {
        path_max.saturating_sub(1 + base_len + PATH_MARGIN + "/leaf.rs".len()) / 2
    }

    /// The thread stack for a `levels`-deep chain: `STACK_BYTES_PER_LEVEL`
    /// per level, rounded up to 16 KiB, at most 64 KiB.
    fn directory_stack(levels: usize) -> usize {
        const STEP: usize = 16 * 1024;
        (levels * STACK_BYTES_PER_LEVEL)
            .div_ceil(STEP)
            .saturating_mul(STEP)
            .min(64 * 1024)
    }

    /// The level count for a chain below `base`, failing the test when the
    /// host leaves fewer than `MIN_DIRECTORY_LEVELS`.
    fn directory_levels_below(base: &Path) -> usize {
        let levels = directory_levels(PATH_MAX, base.as_os_str().len());
        assert!(
            levels >= MIN_DIRECTORY_LEVELS,
            "the temporary directory {} ({} bytes) leaves {levels} directory levels under the \
             {PATH_MAX}-byte PATH_MAX, fewer than the {MIN_DIRECTORY_LEVELS} this test needs; \
             set TMPDIR to a shorter directory",
            base.display(),
            base.as_os_str().len(),
        );
        levels
    }

    #[test]
    #[trace("TC-3246", "FR-356-AC-10")]
    fn directory_levels_fit_the_host_path_max_and_temp_directory() {
        // macOS: a 90-byte `/var/folders/…` temporary directory.
        assert_eq!(directory_levels(1_024, 90), 430);
        assert_eq!(directory_stack(430), 32 * 1024);
        // macOS with a 949-byte temporary directory: too few levels.
        assert!(directory_levels(1_024, 949) < MIN_DIRECTORY_LEVELS);
        // Linux: a 100-byte temporary directory.
        assert_eq!(directory_levels(4_096, 100), 1_961);
        assert_eq!(directory_stack(1_961), 64 * 1024);
        // A base longer than `PATH_MAX` leaves no levels rather than wrapping.
        assert_eq!(directory_levels(1_024, 4_096), 0);
        assert_eq!(directory_stack(MIN_DIRECTORY_LEVELS), 16 * 1024);
    }

    /// FR-356-AC-10: the deepest directory chain the host's `PATH_MAX`
    /// allows below the temporary directory, holding one `.rs` file with a
    /// dangling link beside it, is walked on a stack of 42 bytes per level.
    #[trace("TC-3246", "FR-356-AC-10")]
    #[test]
    fn a_directory_chain_walks_on_a_small_stack() {
        let temp = tempfile::tempdir().expect("a temporary directory");
        let base = fs::canonicalize(temp.path()).expect("the base resolves");
        let levels = directory_levels_below(&base);
        let mut leaf = base.clone();
        let mut name = vec!["a"; levels];
        for _ in 0..levels {
            leaf.push("a");
        }
        fs::create_dir_all(&leaf).expect("create the directory chain");
        fs::write(leaf.join("leaf.rs"), "").expect("write the leaf file");
        // A relative target keeps the link short whatever the base's length:
        // XFS caps a link's target at 1,024 bytes.
        #[cfg(unix)]
        std::os::unix::fs::symlink("missing", base.join("notes")).expect("link to nothing");
        name.push("leaf.rs");
        let walked = base.clone();
        let found = std::thread::Builder::new()
            .stack_size(directory_stack(levels))
            .spawn(move || {
                let mut files = Vec::new();
                walk(
                    &walked,
                    std::slice::from_ref(&walked),
                    &walked,
                    &walked,
                    &mut files,
                )
                .map(|()| files)
                .map_err(|error| error.to_string())
            })
            .expect("spawn the small-stack thread")
            .join()
            .expect("the small-stack thread finishes");
        assert_eq!(found, Ok(vec![name.join("/")]));
    }
}
