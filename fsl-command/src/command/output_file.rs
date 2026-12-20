// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-810: create the compile's output file without replacing what is there.

use super::{Result, RunCause};
use std::{
    io::{self, Write},
    path::Path,
    sync::atomic::{AtomicU64, Ordering},
};

/// Distinguishes the temporary files of concurrent writes in one process.
static NEXT_TEMPORARY: AtomicU64 = AtomicU64::new(0);

/// Temporary names tried before the write reports the I/O failure.
const TEMPORARY_ATTEMPTS: usize = 64;

/// Create `path` holding `bytes`, never replacing what is there.
#[cfg(test)]
pub(super) fn write_new_file(path: &Path, bytes: &[u8]) -> Result<()> {
    write_new_file_cancellable(path, bytes, &filament_exact::Cancel::new(), &|| {}, &|| {})
}

/// Stage the whole output under the caller's staging checkpoints, then
/// sample the publication decision once and atomically make it visible.
pub(super) fn write_new_file_cancellable(
    path: &Path,
    bytes: &[u8],
    cancel: &filament_exact::Cancel,
    staging_checkpoint: &dyn Fn(),
    publication_checkpoint: &dyn Fn(),
) -> Result<()> {
    write_new_file_with_cancel(
        path,
        bytes,
        cancel,
        publication_checkpoint,
        |temporary, target| std::fs::hard_link(temporary, target),
        |file, bytes| {
            for block in bytes.chunks(64 * 1024) {
                staging_checkpoint();
                if cancel.cause().is_some() {
                    return Err(io::Error::from(io::ErrorKind::Interrupted));
                }
                file.write_all(block)?;
            }
            staging_checkpoint();
            if cancel.cause().is_some() {
                return Err(io::Error::from(io::ErrorKind::Interrupted));
            }
            file.sync_all()
        },
    )
}

/// A complete package output staged alongside its target before the joint
/// handoff/package publication decision.
pub(super) struct StagedFile {
    file: tempfile::NamedTempFile,
    path: std::path::PathBuf,
}

impl StagedFile {
    pub(super) fn publish(&self) -> Result<()> {
        rename_noreplace(self.file.path(), &self.path).map_err(|error| {
            if error.kind() == io::ErrorKind::AlreadyExists {
                RunCause::OutputExists {
                    path: self.path.clone(),
                }
            } else {
                RunCause::Io {
                    path: self.path.clone(),
                    error,
                }
            }
        })
    }

    /// The handoff could not be published. Remove only the output this
    /// invocation created and never an unrelated replacement at that path.
    pub(super) fn rollback(&self) {
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            if let (Ok(held), Ok(target)) =
                (self.file.as_file().metadata(), self.path.symlink_metadata())
            {
                if held.dev() == target.dev() && held.ino() == target.ino() {
                    let _ = std::fs::remove_file(&self.path);
                }
            }
        }
    }
}

pub(super) fn stage_new_file(
    path: &Path,
    bytes: &[u8],
    cancel: &filament_exact::Cancel,
) -> Result<StagedFile> {
    super::poll_cancel(cancel)?;
    if path.symlink_metadata().is_ok() {
        return Err(RunCause::OutputExists {
            path: path.to_owned(),
        });
    }
    let io = |error| RunCause::Io {
        path: path.to_owned(),
        error,
    };
    let parent = path
        .parent()
        .filter(|path| !path.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let mut file = tempfile::NamedTempFile::new_in(parent).map_err(io)?;
    for block in bytes.chunks(64 * 1024) {
        super::poll_cancel(cancel)?;
        file.write_all(block).map_err(io)?;
    }
    file.as_file().sync_all().map_err(io)?;
    super::poll_cancel(cancel)?;
    Ok(StagedFile {
        file,
        path: path.to_owned(),
    })
}

/// Replace a checkpoint atomically once the complete staged state has been
/// written. Cancellation leaves any previous checkpoint intact.
pub(super) fn replace_checkpoint(
    path: &Path,
    bytes: &[u8],
    cancel: &filament_exact::Cancel,
    checkpoint: &dyn Fn(),
) -> Result<()> {
    let io = |error| RunCause::Io {
        path: path.to_owned(),
        error,
    };
    super::poll_cancel(cancel)?;
    let parent = path.parent().unwrap_or_else(|| Path::new("."));
    let mut staged = tempfile::NamedTempFile::new_in(parent).map_err(io)?;
    for block in bytes.chunks(64 * 1024) {
        super::poll_cancel(cancel)?;
        staged.write_all(block).map_err(io)?;
    }
    staged.as_file().sync_all().map_err(io)?;
    checkpoint();
    super::poll_cancel(cancel)?;
    staged.persist(path).map_err(|error| io(error.error))?;
    Ok(())
}

/// [`write_new_file`] with the link and write steps injected. `write` puts the
/// bytes in a file; they go first to a sibling temporary file. If staging
/// them fails, the temporary file is removed and the failure reported before
/// `link` runs. `link` attaches the temporary file to `path` and fails when
/// `path` exists, so the target is untouched on every failure and never holds
/// a partial file. When `link` fails for another reason, such as a
/// filesystem without hard links, the staging file is atomically renamed
/// without replacing an existing target.
#[cfg(test)]
fn write_new_file_with(
    path: &Path,
    bytes: &[u8],
    link: impl FnOnce(&Path, &Path) -> io::Result<()>,
    write: impl Fn(&mut std::fs::File, &[u8]) -> io::Result<()>,
) -> Result<()> {
    write_new_file_with_cancel(
        path,
        bytes,
        &filament_exact::Cancel::new(),
        &|| {},
        link,
        write,
    )
}

fn write_new_file_with_cancel(
    path: &Path,
    bytes: &[u8],
    cancel: &filament_exact::Cancel,
    publication_checkpoint: &dyn Fn(),
    link: impl FnOnce(&Path, &Path) -> io::Result<()>,
    write: impl Fn(&mut std::fs::File, &[u8]) -> io::Result<()>,
) -> Result<()> {
    super::poll_cancel(cancel)?;
    let io = |error| RunCause::Io {
        path: path.to_path_buf(),
        error,
    };
    let exists = || RunCause::OutputExists {
        path: path.to_path_buf(),
    };
    if path.symlink_metadata().is_ok() {
        return Err(exists());
    }
    let name = path.file_name().ok_or_else(|| {
        io(io::Error::new(
            io::ErrorKind::InvalidInput,
            "the output path names no file",
        ))
    })?;
    let (temporary, mut file) = create_temporary(path, name).map_err(io)?;
    // This call created `temporary`, so it alone removes it, on every path.
    let staged = write(&mut file, bytes);
    drop(file);
    // A staging stop or write error has no completed output to publish.
    if let Err(cause) = super::poll_cancel(cancel) {
        let _ = std::fs::remove_file(&temporary);
        return Err(cause);
    }
    if let Err(error) = staged {
        let _ = std::fs::remove_file(&temporary);
        return Err(io(error));
    }
    // The completed file has been written and synced. This is the sole
    // publication decision. Cancellation after the link leaves the file.
    publication_checkpoint();
    if let Err(cause) = super::poll_cancel(cancel) {
        let _ = std::fs::remove_file(&temporary);
        return Err(cause);
    }
    let outcome = match link(&temporary, path) {
        Ok(()) => Ok(()),
        Err(error) if error.kind() == io::ErrorKind::AlreadyExists => Err(exists()),
        Err(_) => rename_noreplace(&temporary, path).map_err(|error| {
            if error.kind() == io::ErrorKind::AlreadyExists {
                exists()
            } else {
                io(error)
            }
        }),
    };
    let _ = std::fs::remove_file(&temporary);
    outcome
}

/// Create a sibling temporary file no other call holds.
fn create_temporary(
    path: &Path,
    name: &std::ffi::OsStr,
) -> io::Result<(std::path::PathBuf, std::fs::File)> {
    let mut last = io::Error::from(io::ErrorKind::AlreadyExists);
    for _ in 0..TEMPORARY_ATTEMPTS {
        let mut temporary_name = std::ffi::OsString::from(".");
        temporary_name.push(name);
        temporary_name.push(format!(
            ".{}.{}.tmp",
            std::process::id(),
            NEXT_TEMPORARY.fetch_add(1, Ordering::Relaxed)
        ));
        let temporary = path.with_file_name(temporary_name);
        match std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&temporary)
        {
            Ok(file) => return Ok((temporary, file)),
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => last = error,
            Err(error) => return Err(error),
        }
    }
    Err(last)
}

/// Fallback on a filesystem where hard links are unavailable. Platforms
/// without an atomic no-replace move refuse publication.
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub(crate) fn rename_noreplace(stage: &Path, target: &Path) -> io::Result<()> {
    rustix::fs::renameat_with(
        rustix::fs::CWD,
        stage,
        rustix::fs::CWD,
        target,
        rustix::fs::RenameFlags::NOREPLACE,
    )
    .map_err(|error| io::Error::from_raw_os_error(error.raw_os_error()))
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
pub(crate) fn rename_noreplace(_: &Path, _: &Path) -> io::Result<()> {
    Err(io::ErrorKind::Unsupported.into())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn plain_write(file: &mut std::fs::File, bytes: &[u8]) -> io::Result<()> {
        file.write_all(bytes)
    }

    /// Writes half the bytes, then fails.
    fn failing_write(file: &mut std::fs::File, bytes: &[u8]) -> io::Result<()> {
        file.write_all(&bytes[..bytes.len() / 2])?;
        Err(io::Error::from(io::ErrorKind::StorageFull))
    }

    fn directory_names(directory: &Path) -> Vec<String> {
        let mut names: Vec<String> = std::fs::read_dir(directory)
            .unwrap()
            .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
            .collect();
        names.sort();
        names
    }

    /// FR-810: two writes to one output give one success, one `OutputExists`,
    /// the first bytes, and no temporary file left behind.
    #[test]
    #[ix_trace_rs::trace("TC-2297", "FR-810-AC-2")]
    fn a_second_write_to_the_same_output_is_refused() {
        let directory = tempfile::tempdir().unwrap();
        let target = directory.path().join("out.json");
        write_new_file(&target, b"first").unwrap();
        let error = write_new_file(&target, b"second").unwrap_err();
        assert!(matches!(error, RunCause::OutputExists { .. }), "{error}");
        assert_eq!(std::fs::read(&target).unwrap(), b"first");
        assert_eq!(directory_names(directory.path()), ["out.json"]);
    }

    /// FR-810: concurrent writes in one process never share a temporary file,
    /// so exactly one wins and the others refuse.
    #[test]
    #[ix_trace_rs::trace("TC-2297", "FR-810-AC-2")]
    fn concurrent_writes_to_one_output_have_one_winner() {
        let directory = tempfile::tempdir().unwrap();
        let target = directory.path().join("out.json");
        let results: Vec<bool> = std::thread::scope(|scope| {
            let handles: Vec<_> = (0..8)
                .map(|_| scope.spawn(|| write_new_file(&target, b"bytes")))
                .collect();
            handles
                .into_iter()
                .map(|handle| match handle.join().unwrap() {
                    Ok(()) => true,
                    Err(RunCause::OutputExists { .. }) => false,
                    Err(other) => panic!("{other}"),
                })
                .collect()
        });
        assert_eq!(results.iter().filter(|won| **won).count(), 1);
        assert_eq!(std::fs::read(&target).unwrap(), b"bytes");
        assert_eq!(directory_names(directory.path()), ["out.json"]);
    }

    /// FR-810: a link step that fails for a reason other than the target
    /// existing falls back to an atomic no-replace move.
    #[test]
    #[ix_trace_rs::trace("TC-2297", "FR-810-AC-2")]
    fn a_failed_link_falls_back_to_an_atomic_move() {
        let directory = tempfile::tempdir().unwrap();
        let target = directory.path().join("out.json");
        write_new_file_with(
            &target,
            b"bytes",
            |_, _| Err(io::Error::from(io::ErrorKind::Unsupported)),
            plain_write,
        )
        .unwrap();
        assert_eq!(std::fs::read(&target).unwrap(), b"bytes");
        assert_eq!(directory_names(directory.path()), ["out.json"]);
    }

    /// FR-810: the fallback never replaces a target that appeared meanwhile,
    /// and leaves it and the directory otherwise untouched.
    #[test]
    #[ix_trace_rs::trace("TC-2297", "FR-810-AC-2")]
    fn the_fallback_refuses_a_target_that_appeared() {
        let directory = tempfile::tempdir().unwrap();
        let target = directory.path().join("out.json");
        let error = write_new_file_with(
            &target,
            b"mine",
            |_, target| {
                std::fs::write(target, b"theirs").unwrap();
                Err(io::Error::from(io::ErrorKind::Unsupported))
            },
            plain_write,
        )
        .unwrap_err();
        assert!(matches!(error, RunCause::OutputExists { .. }), "{error}");
        assert_eq!(std::fs::read(&target).unwrap(), b"theirs");
        assert_eq!(directory_names(directory.path()), ["out.json"]);
    }
    /// A deadline that expires while staging leaves the directory empty.
    #[test]
    #[ix_trace_rs::trace("TC-2297", "FR-810-AC-2")]
    fn a_cancelled_staged_write_leaves_nothing() {
        let directory = tempfile::tempdir().unwrap();
        let target = directory.path().join("out.json");
        let cancel = filament_exact::Cancel::new();
        let error = write_new_file_with_cancel(
            &target,
            b"bytes",
            &cancel,
            &|| {},
            |_, _| panic!("cancelled output cannot be published"),
            |file, bytes| {
                plain_write(file, bytes)?;
                cancel.cancel(filament_exact::CancelCause::Deadline);
                Ok(())
            },
        )
        .unwrap_err();
        assert!(
            matches!(error, RunCause::SpineRun(refusal) if matches!(*refusal, fsl_replay::spine::RunRefusal::Cancelled(filament_exact::CancelCause::Deadline)))
        );
        assert!(directory_names(directory.path()).is_empty());
    }

    #[test]
    #[ix_trace_rs::trace("FR-276-AC-7", "FR-810-AC-2")]
    fn cancellation_after_publication_preserves_the_finished_file() {
        let directory = tempfile::tempdir().unwrap();
        let target = directory.path().join("out.json");
        let cancel = filament_exact::Cancel::new();
        write_new_file_with_cancel(
            &target,
            b"completed",
            &cancel,
            &|| {},
            |temporary, target| {
                std::fs::hard_link(temporary, target)?;
                cancel.cancel(filament_exact::CancelCause::Requested);
                Ok(())
            },
            plain_write,
        )
        .expect("publication already completed");
        assert_eq!(std::fs::read(target).unwrap(), b"completed");
        assert_eq!(directory_names(directory.path()), ["out.json"]);
    }

    /// FR-810: a failed staging write removes the temporary file, reports the
    /// I/O failure, and never reaches the link or the target.
    #[test]
    #[ix_trace_rs::trace("TC-2297", "FR-810-AC-2")]
    fn a_failed_staging_write_leaves_nothing_and_skips_the_link() {
        let directory = tempfile::tempdir().unwrap();
        let target = directory.path().join("out.json");
        let error = write_new_file_with(
            &target,
            b"bytes",
            |_, _| panic!("the link must not run after a failed staging write"),
            failing_write,
        )
        .unwrap_err();
        let RunCause::Io { path, .. } = &error else {
            panic!("{error}");
        };
        assert_eq!(path, &target);
        assert!(directory_names(directory.path()).is_empty());
    }
}
