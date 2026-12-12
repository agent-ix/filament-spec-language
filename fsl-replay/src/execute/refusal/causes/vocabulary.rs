// SPDX-License-Identifier: AGPL-3.0-or-later
//! Plain replay-refusal cause data shared below the refusal checker.

/// Why a `frame_operation` object is not the operation's declaring object
/// (FR-116, FSpec FR-323).
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum MalformedOperationReason {
    /// The object names a declaration that is no operation owner (not an
    /// object type, a process or a state machine: a value type, an enum, a
    /// record). The variant keeps its name from before processes and state
    /// machines were owners.
    #[error("the object names a declaration that cannot declare operations")]
    NotAnObjectType,
    /// The object only inherits the operation; the target names the
    /// declaring object.
    #[error("the object only inherits the operation")]
    OnlyInherited,
}

/// Why the replay's read of the run's package bytes refused (FR-940).
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum PackageReadRefusal {
    /// The bytes are not a readable package document.
    #[error("invalid_package: the bytes are not a readable package document")]
    Malformed,
    /// The read could not allocate the bytes it retains.
    #[error("resource_exhausted: the read could not allocate the package bytes")]
    Allocation,
}
