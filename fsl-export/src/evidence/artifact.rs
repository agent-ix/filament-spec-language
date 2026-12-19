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
#[error("{message}")]
pub struct AdmissionError {
    message: String,
    kind: AdmissionFailureKind,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum AdmissionFailureKind {
    Invalid,
    Io,
    Limit,
    Cancelled(filament_exact::CancelCause),
}

impl AdmissionError {
    fn invalid(message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
            kind: AdmissionFailureKind::Invalid,
        }
    }

    fn io(message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
            kind: AdmissionFailureKind::Io,
        }
    }

    fn limit(message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
            kind: AdmissionFailureKind::Limit,
        }
    }

    pub(crate) fn limit_reached(&self) -> bool {
        self.kind == AdmissionFailureKind::Limit
    }

    pub(crate) fn cancelled(&self) -> Option<filament_exact::CancelCause> {
        match self.kind {
            AdmissionFailureKind::Cancelled(cause) => Some(cause),
            _ => None,
        }
    }
}

/// Resolve `path` from a held request directory without following links, then
/// validate and copy from the same opened regular-file descriptor.
#[implements("FR-1022-AC-21")]
pub fn read(directory: &Path, path: &str, maximum: u64) -> Result<Vec<u8>, AdmissionError> {
    read_with_cancel(directory, path, maximum, &filament_exact::Cancel::new())
}

/// Admit and copy evidence under the command route's cancellation handle.
pub fn read_with_cancel(
    directory: &Path,
    path: &str,
    maximum: u64,
    cancel: &filament_exact::Cancel,
) -> Result<Vec<u8>, AdmissionError> {
    poll(cancel)?;
    let relative = Path::new(path);
    if relative.is_absolute() {
        return Err(AdmissionError::invalid(
            "absolute paths are refused".to_owned(),
        ));
    }
    let mut names = Vec::new();
    for component in relative.components() {
        match component {
            Component::CurDir => {}
            Component::Normal(name) => names.push(name),
            Component::ParentDir => {
                return Err(AdmissionError::invalid(
                    "parent traversal is refused".to_owned(),
                ))
            }
            Component::RootDir | Component::Prefix(_) => {
                return Err(AdmissionError::invalid(
                    "absolute paths are refused".to_owned(),
                ))
            }
        }
    }
    if names.is_empty() {
        return Err(AdmissionError::invalid("path must name a file".to_owned()));
    }

    let root = open(
        directory,
        OFlag::O_RDONLY | OFlag::O_DIRECTORY | OFlag::O_CLOEXEC | OFlag::O_NOFOLLOW,
        Mode::empty(),
    )
    .map_err(|error| AdmissionError::io(format!("cannot open request directory: {error}")))?;
    let mut parent = root;
    for name in &names[..names.len() - 1] {
        poll(cancel)?;
        parent = openat(
            &parent,
            Path::new(name),
            OFlag::O_RDONLY | OFlag::O_DIRECTORY | OFlag::O_CLOEXEC | OFlag::O_NOFOLLOW,
            Mode::empty(),
        )
        .map_err(|error| {
            AdmissionError::invalid(format!(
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
        AdmissionError::invalid(format!("file is unavailable or a symlink: {error}"))
    })?;
    copy_opened(descriptor, maximum, cancel)
}

fn poll(cancel: &filament_exact::Cancel) -> Result<(), AdmissionError> {
    match cancel.cause() {
        Some(cause) => Err(AdmissionError {
            message: "route cancelled".to_owned(),
            kind: AdmissionFailureKind::Cancelled(cause),
        }),
        None => Ok(()),
    }
}

fn copy_opened(
    descriptor: std::os::fd::OwnedFd,
    maximum: u64,
    cancel: &filament_exact::Cancel,
) -> Result<Vec<u8>, AdmissionError> {
    poll(cancel)?;
    let metadata = fstat(&descriptor)
        .map_err(|error| AdmissionError::io(format!("cannot inspect opened file: {error}")))?;
    if !SFlag::from_bits_truncate(metadata.st_mode).contains(SFlag::S_IFREG) {
        return Err(AdmissionError::invalid(
            "evidence path must name a regular file".to_owned(),
        ));
    }
    let size = u64::try_from(metadata.st_size).map_err(|_| {
        AdmissionError::invalid("evidence file has an invalid metadata size".to_owned())
    })?;
    if size > maximum {
        return Err(AdmissionError::limit(format!(
            "file exceeds the per-file limit of {maximum} bytes"
        )));
    }
    let file = File::from(descriptor);
    let mut bytes = Vec::new();
    let mut file = file.take(maximum.saturating_add(1));
    let mut buffer = [0u8; 64 * 1024];
    loop {
        poll(cancel)?;
        let count = file
            .read(&mut buffer)
            .map_err(|error| AdmissionError::io(format!("cannot copy opened file: {error}")))?;
        if count == 0 {
            break;
        }
        bytes.extend_from_slice(&buffer[..count]);
    }
    poll(cancel)?;
    let copied_size = u64::try_from(bytes.len()).map_err(|_| {
        AdmissionError::invalid("copied evidence size is not representable".to_owned())
    })?;
    if copied_size > maximum {
        return Err(AdmissionError::limit(format!(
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
        let error = read(directory.path(), "nested/artifact", 4).unwrap_err();
        assert!(error.to_string().contains("limit"));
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
        assert!(read(directory.path(), ".", 64).is_err());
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

        assert_eq!(
            copy_opened(descriptor, 64, &filament_exact::Cancel::new()).unwrap(),
            b"original proof"
        );
    }
}
