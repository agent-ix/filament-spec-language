// SPDX-License-Identifier: AGPL-3.0-or-later
//! The in-memory file tree and its move into place: the tree is written into
//! a sibling temporary directory and renamed, so a failure leaves nothing at
//! the requested path or beside it.

use filament_exact::{Bounds, Needed, PhysicalStop, Stop, StorageBudget, StorageLease};
use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Component, Path};

use super::{poll_cancel, Environment, Error};

/// Relative path to exact bytes, in path order.
#[derive(Debug)]
pub(super) struct Files<'a> {
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
    files: BTreeMap<String, File>,
    /// Each file's name in lower case, to the name itself: Windows treats two
    /// names that differ only in letter case as one file.
    folded: BTreeMap<String, String>,
    /// The directory prefixes of the files, in lower case.
    directories: BTreeSet<String>,
}

#[derive(Debug)]
struct File {
    contents: Vec<u8>,
    _storage: StorageLease,
}

impl<'a> Files<'a> {
    pub(super) fn new(bounds: &'a Bounds, storage: &'a StorageBudget) -> Self {
        Self {
            bounds,
            storage,
            files: BTreeMap::new(),
            folded: BTreeMap::new(),
            directories: BTreeSet::new(),
        }
    }

    fn reserve(&self, bytes: usize) -> Result<StorageLease, Error> {
        self.bounds.poll().map_err(Error::Stopped)?;
        let bytes = u64::try_from(bytes).map_err(|_| {
            Error::Stopped(Stop::Physical(PhysicalStop::Capacity {
                requested: Needed::Unrepresentable,
            }))
        })?;
        self.storage.reserve(bytes).map_err(Error::Stopped)
    }

    pub(super) fn copy(&mut self, path: &str, bytes: &[u8]) -> Result<(), Error> {
        let storage = self.reserve(bytes.len())?;
        let mut contents = Vec::new();
        contents.try_reserve_exact(bytes.len()).map_err(|_| {
            Error::Stopped(Stop::Physical(PhysicalStop::Allocation {
                requested_bytes: bytes.len(),
            }))
        })?;
        for chunk in bytes.chunks(8192) {
            self.bounds.poll().map_err(Error::Stopped)?;
            contents.extend_from_slice(chunk);
        }
        self.insert_file(
            path,
            File {
                contents,
                _storage: storage,
            },
        )
    }

    /// Add `contents` at `path`, which must stay inside the directory. A name
    /// that Windows takes for another file's, or for a directory that another
    /// file's path runs through, is [`Error::Label`].
    #[implements("FR-517-AC-35")]
    pub(super) fn insert(&mut self, path: &str, contents: Vec<u8>) -> Result<(), Error> {
        let storage = self.reserve(contents.capacity())?;
        self.insert_file(
            path,
            File {
                contents,
                _storage: storage,
            },
        )
    }

    fn insert_file(&mut self, path: &str, file: File) -> Result<(), Error> {
        inside(path)?;
        let folded: String = path.chars().flat_map(char::to_lowercase).collect();
        let prefixes: Vec<&str> = folded
            .match_indices('/')
            .map(|(at, _)| &folded[..at])
            .collect();
        let clashes = self.folded.get(&folded).is_some_and(|held| held != path)
            || self.directories.contains(&folded)
            || prefixes
                .iter()
                .any(|prefix| self.folded.contains_key(*prefix));
        if clashes {
            return Err(Error::Label {
                label: path.to_owned(),
            });
        }
        self.directories
            .extend(prefixes.into_iter().map(str::to_owned));
        self.folded.insert(folded, path.to_owned());
        self.files.insert(path.to_owned(), file);
        Ok(())
    }

    pub(super) fn iter(&self) -> impl Iterator<Item = (&String, &[u8])> {
        self.files
            .iter()
            .map(|(path, file)| (path, file.contents.as_slice()))
    }
}

/// Refuse a relative `path` that is empty or leaves the directory.
fn inside(path: &str) -> Result<(), Error> {
    let inside = !path.is_empty()
        && Path::new(path)
            .components()
            .all(|component| matches!(component, Component::Normal(_)));
    if inside {
        Ok(())
    } else {
        Err(Error::Label {
            label: path.to_owned(),
        })
    }
}

/// The bytes of the file at the relative `path` inside `root`, at most
/// `ceiling` of them: a longer file is refused, not truncated. Every
/// directory on the way must be a real directory and the file a regular
/// file, so a symbolic link cannot reach outside `root` and a FIFO or device
/// cannot block the read; anything else is [`Error::Label`].
pub(super) fn read(root: &Path, path: &str, ceiling: usize) -> Result<Vec<u8>, Error> {
    use std::io::Read as _;
    inside(path)?;
    let target = root.join(path);
    let failed = io_read(&target);
    let label = || Error::Label {
        label: path.to_owned(),
    };
    let mut reached = root.to_path_buf();
    let mut components = Path::new(path).components().peekable();
    while let Some(component) = components.next() {
        reached.push(component);
        let kind = std::fs::symlink_metadata(&reached)
            .map_err(&failed)?
            .file_type();
        let expected = if components.peek().is_some() {
            kind.is_dir()
        } else {
            kind.is_file()
        };
        if !expected {
            return Err(label());
        }
    }
    let file = std::fs::File::open(&target).map_err(&failed)?;
    let limit = u64::try_from(ceiling).unwrap_or(u64::MAX);
    let mut bytes = Vec::new();
    file.take(limit.saturating_add(1))
        .read_to_end(&mut bytes)
        .map_err(&failed)?;
    if bytes.len() > ceiling {
        return Err(failed(std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            format!("over the {ceiling}-byte ceiling; it is not truncated"),
        )));
    }
    Ok(bytes)
}

fn io_read(path: &Path) -> impl Fn(std::io::Error) -> Error + '_ {
    move |source| Error::Read {
        path: path.display().to_string(),
        source,
    }
}

/// Whether anything exists at `path`, a dangling link included.
pub(super) fn exists(path: &Path) -> bool {
    std::fs::symlink_metadata(path).is_ok()
}

fn io(path: &Path) -> impl Fn(std::io::Error) -> Error + '_ {
    move |source| Error::Io {
        path: path.display().to_string(),
        source,
    }
}

/// The complete private handoff tree awaiting the invocation's publication decision.
pub(crate) struct StagedTree {
    temporary: tempfile::TempDir,
}

impl StagedTree {
    /// Publish the prepared tree without replacing a concurrently created target.
    pub(crate) fn publish(self, directory: &Path) -> Result<(), Error> {
        if exists(directory) {
            return Err(Error::Exists {
                path: directory.display().to_string(),
            });
        }
        crate::command::rename_noreplace(self.temporary.path(), directory)
            .map_err(io(directory))?;
        // The temporary name is now absent. Do not have the TempDir remove
        // anything that may subsequently be created under that name.
        let _ = self.temporary.keep();
        Ok(())
    }
}

/// Build the complete private tree, retaining the original cancellation handle.
pub(super) fn stage(
    directory: &Path,
    files: &Files<'_>,
    environment: &dyn Environment,
    cancel: &filament_exact::Cancel,
) -> Result<StagedTree, Error> {
    poll_cancel(cancel)?;
    if exists(directory) {
        return Err(Error::Exists {
            path: directory.display().to_string(),
        });
    }
    let parent = directory
        .parent()
        .filter(|path| !path.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let temporary = tempfile::Builder::new()
        .prefix(".handoff-writing-")
        .tempdir_in(parent)
        .map_err(io(parent))?;
    build(temporary.path(), files, environment, cancel)?;
    poll_cancel(cancel)?;
    Ok(StagedTree { temporary })
}

fn build(
    root: &Path,
    files: &Files,
    environment: &dyn Environment,
    cancel: &filament_exact::Cancel,
) -> Result<(), Error> {
    for (index, (path, contents)) in files.iter().enumerate() {
        poll_cancel(cancel)?;
        let target = root.join(path);
        if let Some(parent) = target.parent() {
            std::fs::create_dir_all(parent).map_err(io(parent))?;
        }
        environment
            .write_file_with_cancel(index, &target, contents, cancel)
            .map_err(|error| {
                if let Some(cause) = cancel.cause() {
                    Error::Cancelled(cause)
                } else {
                    io(&target)(error)
                }
            })?;
    }
    Ok(())
}
