// SPDX-License-Identifier: AGPL-3.0-or-later
//! Race-safe admission and copying of an export evidence member.

use ix_trace_rs::implements;
use nix::{
    fcntl::{open, openat, OFlag},
    sys::stat::{fstat, Mode, SFlag},
};
use std::{
    fs::File,
    io::Read,
    path::{Component, Path},
};

/// A path or file that cannot be admitted as evidence input.
#[derive(Debug, thiserror::Error)]
pub(super) enum AdmissionError {
    /// The member is not a relative rooted path.
    #[error("{0}")]
    Invalid(String),
    /// The host could not safely open or read the member.
    #[error("{0}")]
    Io(String),
    /// The opened file exceeded the per-file evidence ceiling.
    #[error("{0}")]
    Limit(String),
}

/// Resolve `path` from a held request directory without following links, then
/// validate and copy from the same opened regular-file descriptor.
#[implements("FR-1022-AC-21")]
pub(super) fn read(directory: &Path, path: &str, maximum: u64) -> Result<Vec<u8>, AdmissionError> {
    let relative = Path::new(path);
    if relative.is_absolute() {
        return Err(AdmissionError::Invalid(
            "absolute paths are refused".to_owned(),
        ));
    }
    let mut names = Vec::new();
    for component in relative.components() {
        match component {
            Component::CurDir => {}
            Component::Normal(name) => names.push(name),
            Component::ParentDir => {
                return Err(AdmissionError::Invalid(
                    "parent traversal is refused".to_owned(),
                ))
            }
            Component::RootDir | Component::Prefix(_) => {
                return Err(AdmissionError::Invalid(
                    "absolute paths are refused".to_owned(),
                ))
            }
        }
    }
    if names.is_empty() {
        return Err(AdmissionError::Invalid("path must name a file".to_owned()));
    }

    let root = open(
        directory,
        OFlag::O_RDONLY | OFlag::O_DIRECTORY | OFlag::O_CLOEXEC | OFlag::O_NOFOLLOW,
        Mode::empty(),
    )
    .map_err(|error| AdmissionError::Io(format!("cannot open request directory: {error}")))?;
    let mut parent = root;
    for name in &names[..names.len() - 1] {
        parent = openat(
            &parent,
            Path::new(name),
            OFlag::O_RDONLY | OFlag::O_DIRECTORY | OFlag::O_CLOEXEC | OFlag::O_NOFOLLOW,
            Mode::empty(),
        )
        .map_err(|error| {
            AdmissionError::Invalid(format!(
                "path component is unavailable or a symlink: {error}"
            ))
        })?;
    }
    let descriptor = openat(
        &parent,
        Path::new(names[names.len() - 1]),
        OFlag::O_RDONLY | OFlag::O_CLOEXEC | OFlag::O_NOFOLLOW | OFlag::O_NONBLOCK,
        Mode::empty(),
    )
    .map_err(|error| {
        AdmissionError::Invalid(format!("file is unavailable or a symlink: {error}"))
    })?;
    copy_opened(descriptor, maximum)
}

fn copy_opened(descriptor: std::os::fd::OwnedFd, maximum: u64) -> Result<Vec<u8>, AdmissionError> {
    let metadata = fstat(&descriptor)
        .map_err(|error| AdmissionError::Io(format!("cannot inspect opened file: {error}")))?;
    if !SFlag::from_bits_truncate(metadata.st_mode).contains(SFlag::S_IFREG) {
        return Err(AdmissionError::Invalid(
            "evidence path must name a regular file".to_owned(),
        ));
    }
    let size = u64::try_from(metadata.st_size).map_err(|_| {
        AdmissionError::Invalid("evidence file has an invalid metadata size".to_owned())
    })?;
    if size > maximum {
        return Err(AdmissionError::Limit(format!(
            "file exceeds the per-file limit of {maximum} bytes"
        )));
    }
    let file = File::from(descriptor);
    let mut bytes = Vec::new();
    file.take(maximum.saturating_add(1))
        .read_to_end(&mut bytes)
        .map_err(|error| AdmissionError::Io(format!("cannot copy opened file: {error}")))?;
    let copied_size = u64::try_from(bytes.len()).map_err(|_| {
        AdmissionError::Invalid("copied evidence size is not representable".to_owned())
    })?;
    if copied_size > maximum {
        return Err(AdmissionError::Limit(format!(
            "file grew beyond the per-file limit of {maximum} bytes while being copied"
        )));
    }
    Ok(bytes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1022-AC-21")]
    fn rooted_relative_paths_are_normalized_and_copied_from_the_opened_file() {
        let directory = tempfile::tempdir().unwrap();
        std::fs::create_dir(directory.path().join("nested")).unwrap();
        std::fs::write(directory.path().join("nested/artifact"), b"proof").unwrap();
        assert_eq!(
            read(directory.path(), "./nested/./artifact", 5).unwrap(),
            b"proof"
        );
        assert!(matches!(
            read(directory.path(), "nested/artifact", 4),
            Err(AdmissionError::Limit(message)) if message.contains("limit")
        ));
    }

    #[test]
    #[trace("FR-1022-AC-21")]
    fn absolute_parent_and_symlink_paths_are_refused() {
        let directory = tempfile::tempdir().unwrap();
        std::fs::create_dir(directory.path().join("real")).unwrap();
        std::fs::write(directory.path().join("real/artifact"), b"proof").unwrap();
        std::os::unix::fs::symlink("real", directory.path().join("linked")).unwrap();
        std::os::unix::fs::symlink("real/artifact", directory.path().join("final-link")).unwrap();

        for path in [
            "/tmp/outside",
            "../outside",
            "linked/artifact",
            "final-link",
        ] {
            assert!(read(directory.path(), path, 64).is_err(), "{path}");
        }
        assert!(matches!(
            read(directory.path(), ".", 64),
            Err(AdmissionError::Invalid(_))
        ));
    }

    #[test]
    #[trace("FR-1022-AC-21")]
    fn directories_and_other_non_regular_files_are_refused() {
        let directory = tempfile::tempdir().unwrap();
        std::fs::create_dir(directory.path().join("subdir")).unwrap();
        assert!(read(directory.path(), "subdir", 64).is_err());

        let fifo = directory.path().join("fifo");
        nix::unistd::mkfifo(&fifo, Mode::S_IRUSR | Mode::S_IWUSR).unwrap();
        assert!(read(directory.path(), "fifo", 64).is_err());
    }

    #[test]
    #[trace("FR-1022-AC-21")]
    fn replacing_the_path_after_open_does_not_redirect_the_copy() {
        let directory = tempfile::tempdir().unwrap();
        let path = directory.path().join("artifact");
        let moved = directory.path().join("original");
        std::fs::write(&path, b"original proof").unwrap();
        let descriptor = open(
            &path,
            OFlag::O_RDONLY | OFlag::O_CLOEXEC | OFlag::O_NOFOLLOW,
            Mode::empty(),
        )
        .unwrap();
        std::fs::rename(&path, &moved).unwrap();
        std::fs::write(&path, b"replacement proof").unwrap();

        assert_eq!(copy_opened(descriptor, 64).unwrap(), b"original proof");
    }
}
