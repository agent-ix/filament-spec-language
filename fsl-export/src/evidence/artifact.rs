// SPDX-License-Identifier: AGPL-3.0-or-later
//! Race-safe admission and copying of an export evidence member.

use filament_exact::{Cancel, Needed, StopCause, StopNeeded, StopRecord, StopUnit, StorageLease};
use filament_process_runner::proof::ProofBudget;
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
    ProofStopped,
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

#[derive(Clone, Copy)]
enum ReadScope<'a> {
    Route(&'a Cancel),
    Proof(&'a ProofBudget, LeanArtifact),
}

/// Caller source is admitted as a request member. A compiled proof reaching
/// the same byte ceiling instead stops the running proof.
#[derive(Clone, Copy)]
pub(super) enum LeanArtifact {
    Source,
    Compiled,
}

pub(super) const ARTIFACT_LIMIT: &str = "export_evidence.max_artifact";

impl ReadScope<'_> {
    fn poll(self) -> Result<(), AdmissionError> {
        match self {
            Self::Route(cancel) => match cancel.cause() {
                Some(cause) => Err(AdmissionError {
                    message: "route cancelled".to_owned(),
                    kind: AdmissionFailureKind::Cancelled(cause),
                }),
                None => Ok(()),
            },
            Self::Proof(proof, _) => proof.poll().map_err(|_| proof_stopped()),
        }
    }

    fn retain(self, bytes: usize) -> Result<Option<StorageLease>, AdmissionError> {
        match self {
            Self::Route(_) => Ok(None),
            Self::Proof(proof, _) => proof
                .retain(u64::try_from(bytes).unwrap_or(u64::MAX))
                .map(Some)
                .map_err(|_| proof_stopped()),
        }
    }

    fn limit(self, maximum: u64, message: String) -> AdmissionError {
        if let Self::Proof(proof, LeanArtifact::Compiled) = self {
            let stop = StopRecord::limit(
                StopCause::InputLimit,
                ARTIFACT_LIMIT,
                maximum,
                StopNeeded {
                    amount: Needed::from_size(u128::from(maximum) + 1),
                    unit: StopUnit::Bytes,
                },
            )
            .expect("the named evidence byte limit is an input bound");
            proof.stop(stop);
        }
        AdmissionError::limit(message)
    }

    fn check_size(self, size: u64, maximum: u64) -> Result<(), AdmissionError> {
        if size > maximum {
            return Err(self.limit(
                maximum,
                format!("file exceeds the per-file limit of {maximum} bytes"),
            ));
        }
        Ok(())
    }
}

fn proof_stopped() -> AdmissionError {
    AdmissionError {
        message: "the proof budget stopped the artifact copy".to_owned(),
        kind: AdmissionFailureKind::ProofStopped,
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
    read_in_scope(directory, path, maximum, ReadScope::Route(cancel)).map(|(bytes, _)| bytes)
}

/// Read and retain the bytes under the same memory account as the Lean child.
pub(super) fn read_with_proof(
    directory: &Path,
    path: &str,
    maximum: u64,
    proof: &ProofBudget,
    artifact: LeanArtifact,
) -> Result<(Vec<u8>, StorageLease), AdmissionError> {
    let (bytes, storage) =
        read_in_scope(directory, path, maximum, ReadScope::Proof(proof, artifact))?;
    Ok((
        bytes,
        storage.expect("a proof-scoped copy always reserves its buffer"),
    ))
}

/// Admit a generated olean under the same per-file cap and shared memory
/// account as the copied proof before passing it to the inspector.
pub(super) fn retain_generated_olean(
    size: u64,
    maximum: u64,
    proof: &ProofBudget,
) -> Result<StorageLease, AdmissionError> {
    let scope = ReadScope::Proof(proof, LeanArtifact::Compiled);
    scope.poll()?;
    scope.check_size(size, maximum)?;
    proof.retain(size).map_err(|_| proof_stopped())
}

fn read_in_scope(
    directory: &Path,
    path: &str,
    maximum: u64,
    scope: ReadScope<'_>,
) -> Result<(Vec<u8>, Option<StorageLease>), AdmissionError> {
    scope.poll()?;
    let relative = Path::new(path);
    if relative.is_absolute() {
        return Err(AdmissionError::invalid(
            "absolute paths are refused".to_owned(),
        ));
    }
    for component in relative.components() {
        scope.poll()?;
        match component {
            Component::CurDir | Component::Normal(_) => {}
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
    let mut names = relative
        .components()
        .filter_map(|component| match component {
            Component::Normal(name) => Some(name),
            _ => None,
        });
    let Some(mut final_name) = names.next() else {
        return Err(AdmissionError::invalid("path must name a file".to_owned()));
    };

    let root = open(
        directory,
        OFlag::O_RDONLY | OFlag::O_DIRECTORY | OFlag::O_CLOEXEC | OFlag::O_NOFOLLOW,
        Mode::empty(),
    )
    .map_err(|error| AdmissionError::io(format!("cannot open request directory: {error}")))?;
    let mut parent = root;
    for name in names {
        scope.poll()?;
        parent = openat(
            &parent,
            Path::new(final_name),
            OFlag::O_RDONLY | OFlag::O_DIRECTORY | OFlag::O_CLOEXEC | OFlag::O_NOFOLLOW,
            Mode::empty(),
        )
        .map_err(|error| {
            AdmissionError::invalid(format!(
                "path component is unavailable or a symlink: {error}"
            ))
        })?;
        final_name = name;
    }
    scope.poll()?;
    let descriptor = openat(
        &parent,
        Path::new(final_name),
        OFlag::O_RDONLY | OFlag::O_CLOEXEC | OFlag::O_NOFOLLOW | OFlag::O_NONBLOCK,
        Mode::empty(),
    )
    .map_err(|error| {
        AdmissionError::invalid(format!("file is unavailable or a symlink: {error}"))
    })?;
    copy_opened(descriptor, maximum, scope)
}

fn copy_opened(
    descriptor: std::os::fd::OwnedFd,
    maximum: u64,
    scope: ReadScope<'_>,
) -> Result<(Vec<u8>, Option<StorageLease>), AdmissionError> {
    scope.poll()?;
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
    scope.check_size(size, maximum)?;
    let mut file = File::from(descriptor);
    let mut bytes = Vec::new();
    let initial = usize::try_from(size).map_err(|_| {
        AdmissionError::invalid("evidence file size is not representable".to_owned())
    })?;
    let mut storage = grow_buffer(&mut bytes, initial, scope)?;
    let mut copied = 0;
    loop {
        scope.poll()?;
        if copied == bytes.len() {
            let mut next = [0];
            if read_file(&mut file, &mut next)? == 0 {
                break;
            }
            if u64::try_from(copied).unwrap_or(u64::MAX) >= maximum {
                return Err(scope.limit(
                    maximum,
                    format!(
                        "file grew beyond the per-file limit of {maximum} bytes while being copied"
                    ),
                ));
            }
            let maximum = usize::try_from(maximum).unwrap_or(usize::MAX);
            let next_size = copied.saturating_add(64 * 1024).min(maximum);
            storage = grow_buffer(&mut bytes, next_size, scope)?;
            bytes[copied] = next[0];
            copied += 1;
        } else {
            let chunk_end = copied.saturating_add(64 * 1024).min(bytes.len());
            let count = read_file(&mut file, &mut bytes[copied..chunk_end])?;
            if count == 0 {
                break;
            }
            copied += count;
        }
    }
    scope.poll()?;
    bytes.truncate(copied);
    Ok((bytes, storage))
}

fn read_file(file: &mut File, bytes: &mut [u8]) -> Result<usize, AdmissionError> {
    file.read(bytes)
        .map_err(|error| AdmissionError::io(format!("cannot copy opened file: {error}")))
}

fn grow_buffer(
    bytes: &mut Vec<u8>,
    size: usize,
    scope: ReadScope<'_>,
) -> Result<Option<StorageLease>, AdmissionError> {
    // The previous allocation is still charged while the new one can coexist.
    let storage = scope.retain(size)?;
    bytes
        .try_reserve_exact(size - bytes.len())
        .map_err(|error| {
            AdmissionError::io(format!("cannot allocate the evidence buffer: {error}"))
        })?;
    bytes.resize(size, 0);
    Ok(storage)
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
            copy_opened(descriptor, 64, ReadScope::Route(&Cancel::new()))
                .unwrap()
                .0,
            b"original proof"
        );
    }

    #[test]
    #[trace("FR-1022-AC-19", "FSpec-FR-833-AC-27")]
    fn lean_source_and_olean_share_live_memory_with_the_next_child() {
        use filament_process_runner::proof::ProofCeilings;
        use std::{num::NonZeroU64, time::Instant};

        let directory = tempfile::tempdir().unwrap();
        std::fs::write(directory.path().join("source.lean"), b"draft").unwrap();
        std::fs::write(directory.path().join("proof.olean"), b"compiled").unwrap();
        let proof = ProofBudget::new(
            Instant::now(),
            ProofCeilings {
                memory_bytes: NonZeroU64::new(32).unwrap(),
                ..ProofCeilings::default()
            },
            None,
            None,
            &Cancel::new(),
        );
        let (source, source_storage) = read_with_proof(
            directory.path(),
            "source.lean",
            32,
            &proof,
            LeanArtifact::Source,
        )
        .unwrap();
        let (olean, olean_storage) = read_with_proof(
            directory.path(),
            "proof.olean",
            32,
            &proof,
            LeanArtifact::Compiled,
        )
        .unwrap();
        assert_eq!((&source[..], &olean[..]), (&b"draft"[..], &b"compiled"[..]));
        let generated_storage = retain_generated_olean(12, 12, &proof).unwrap();
        let child = proof.child(None).unwrap();
        assert_eq!(child.memory_bytes().get(), 7);
        drop(child);
        drop(generated_storage);
        drop(olean);
        drop(olean_storage);
        assert_eq!(proof.child(None).unwrap().memory_bytes().get(), 27);
        drop(source);
        drop(source_storage);
        assert_eq!(proof.memory().live(), 0);
    }

    #[test]
    #[trace("FR-1022-AC-19", "FSpec-FR-833-AC-28")]
    fn lean_compiled_artifact_limit_retains_the_first_stop() {
        use filament_exact::CancelCause;
        use filament_process_runner::proof::ProofCeilings;
        use std::time::Instant;

        let directory = tempfile::tempdir().unwrap();
        std::fs::write(directory.path().join("proof.olean"), b"compiled").unwrap();
        let caller = Cancel::new();
        let proof = ProofBudget::new(
            Instant::now(),
            ProofCeilings::default(),
            None,
            None,
            &caller,
        );
        let error = read_with_proof(
            directory.path(),
            "proof.olean",
            7,
            &proof,
            LeanArtifact::Compiled,
        )
        .unwrap_err();
        assert!(error.limit_reached());
        caller.cancel(CancelCause::Requested);
        let stop = proof.poll().unwrap_err();
        assert_eq!(stop.cause, StopCause::InputLimit);
        assert_eq!(stop.setting, Some(ARTIFACT_LIMIT));
        assert_eq!(stop.bound, Some(7));
        assert_eq!(proof.memory().live(), 0);
    }

    #[test]
    #[trace("FR-1022-AC-19")]
    fn lean_generated_artifact_over_the_size_cap_stops_before_reservation() {
        use filament_process_runner::proof::ProofCeilings;
        use std::time::Instant;

        let proof = ProofBudget::new(
            Instant::now(),
            ProofCeilings::default(),
            None,
            None,
            &Cancel::new(),
        );
        let error = retain_generated_olean(13, 12, &proof).unwrap_err();
        assert!(error.limit_reached());
        let stop = proof.poll().unwrap_err();
        assert_eq!(stop.cause, StopCause::InputLimit);
        assert_eq!(stop.setting, Some(ARTIFACT_LIMIT));
        assert_eq!(stop.bound, Some(12));
        assert_eq!(proof.memory().live(), 0);
    }
}
