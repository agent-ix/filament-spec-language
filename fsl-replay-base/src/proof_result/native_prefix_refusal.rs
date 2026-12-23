// SPDX-License-Identifier: AGPL-3.0-or-later
//! Why a strict native protocol prefix, or a recording read charged against
//! its original owner, was refused (FR-895), as a proof result names it.

use ix_trace_rs::implements;

/// The supplied member that failed to name the original native successor.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeProtocolPrefixMember {
    /// Transition identity.
    Transition,
    /// Optional send record, including presence.
    SendRecord,
    /// The pre-state recovery summary carried by a finish step.
    RecoverySummary,
    /// Full concrete post-state identity.
    PostState,
}

/// A strict prefix could not be established over the original native owner.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum NativeProtocolPrefixRefusal {
    /// The genuine input carries no original ledger/identity policy.
    #[error("native prefix has no original reference budget")]
    MissingBudget,
    /// A nominally equal but different ledger is not the original owner.
    #[error("native prefix reference budget is foreign")]
    ForeignBudget,
    /// The supplied, actual-input and native-system identity policies differ.
    #[error("native prefix identity policy differs from its original owner")]
    IdentityPolicy {
        /// The supplied original operation's identity ceiling.
        expected: filament_semantic_value::identity_limits::IdentityLimits,
        /// The genuine input's actual ceiling.
        input: filament_semantic_value::identity_limits::IdentityLimits,
        /// The already constructed native system's actual ceiling.
        system: filament_semantic_value::identity_limits::IdentityLimits,
    },
    /// The system has no original request token attached.
    #[error("native prefix has no original cancellation handle")]
    MissingCancellation,
    /// A different request token cannot replace the original handle.
    #[error("native prefix cancellation handle is foreign")]
    ForeignCancellation,
    /// The original route stopped the prefix: a value limit, its storage
    /// bound, a cancellation (with its exact cause) or a physical failure.
    #[error("native prefix stopped")]
    Stopped {
        /// The kernel stop, as it arose.
        stop: filament_exact::Stop,
        /// Original non-owning first-denial location.
        locus: Option<filament_contract_model::NativeJoinLocus>,
    },
    /// A requirement evaluation stopped with an admitted portable record.
    #[error("recording requirement evaluation stopped")]
    RecordedStop(Box<fsl_foundation::stop_record::StopRecord>),
    /// The existing identity codec's typed refusal.
    #[error(transparent)]
    Key(fsl_eval::simulation::model::ModelKeyError),
    /// The existing engine's typed expansion refusal.
    #[error(transparent)]
    Expansion(fsl_eval::simulation::model::ModelKeyExpansionError),
    /// The numeric initial selector is outside the original lazy roots.
    #[error("native prefix initial selector {index} is unavailable")]
    Initial {
        /// Original raw selector, not an external workflow identity.
        index: usize,
    },
    /// A supplied wrapper could not match the original native successor.
    #[error("native prefix step {step} disagrees at {member:?}")]
    Mismatch {
        /// Original supplied prefix index.
        step: usize,
        /// Member whose native value could not be established.
        member: NativeProtocolPrefixMember,
    },
    /// An original method bound prevents completing the matching decision.
    #[error("native prefix step {step} is limited by the original engine")]
    Limited {
        /// Original supplied prefix index.
        step: usize,
        /// Original memory-bound cut.
        memory: bool,
        /// Original message-bound cut.
        messages: bool,
        /// Original live-instance-bound cut.
        instances: bool,
    },
    /// The actual original ledger mutex is poisoned.
    #[error("native prefix original ledger is poisoned")]
    Poisoned,
    /// The original structural node codec's exact malformed/allocation cause.
    #[error(transparent)]
    NodeWire(fsl_foundation::node_wire::NodeWireError),
    /// The original canonical candidate-byte reader's exact cause and location.
    #[error(transparent)]
    JsonRead(filament_canonical::ReadError),
    /// An arbitrary numeric lexeme has no original owned token at this position.
    #[error("recording numeric token has no exact original owner at {pointer:?}")]
    NumberHintMismatch {
        /// Admitted RFC 6901 pointer within the candidate result document.
        pointer: String,
    },
    /// The original protocol wrapper's structural refusal, without native authority.
    #[error(transparent)]
    StepWire(#[from] crate::outcome::TemporalCounterexampleReadRefusal),
    /// A supported owner invariant failed without a supplied state to trust.
    #[error("native prefix owner fault: {0}")]
    Fault(&'static str),
}

impl From<fsl_eval::simulation::model::ModelKeyError> for NativeProtocolPrefixRefusal {
    fn from(error: fsl_eval::simulation::model::ModelKeyError) -> Self {
        Self::Key(error)
    }
}

impl NativeProtocolPrefixRefusal {
    /// The exact original cancellation cause, if the prefix was cancelled.
    #[must_use]
    pub fn cancellation(&self) -> Option<filament_exact::CancelCause> {
        use fsl_eval::simulation::model::{ModelKeyError, ModelKeyExpansionError};

        match self {
            Self::Stopped {
                stop: filament_exact::Stop::Cancelled { cause },
                ..
            } => Some(*cause),
            Self::RecordedStop(record) => cancellation_of(record),
            Self::Key(ModelKeyError::Stopped(record))
            | Self::Expansion(ModelKeyExpansionError::Key(ModelKeyError::Stopped(record))) => {
                cancellation_of(record)
            }
            _ => None,
        }
    }
}

fn cancellation_of(
    record: &fsl_foundation::stop_record::StopRecord,
) -> Option<filament_exact::CancelCause> {
    use filament_exact::CancelCause;
    use fsl_foundation::stop_record::StopCause;

    match record.cause {
        StopCause::Cancelled => Some(CancelCause::Requested),
        StopCause::Deadline => Some(CancelCause::Deadline),
        _ => None,
    }
}

/// Observe the original native-join owner before and after producer-owned
/// recording work: its first visit denial, its route bounds and the system's
/// request token.
///
/// # Errors
/// The stop the route or token raised.
#[implements("FR-895-AC-56", "FR-895-AC-57")]
pub fn admit_recording_read_work(
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<(), NativeProtocolPrefixRefusal> {
    use NativeProtocolPrefixRefusal as Refusal;
    let stopped = |stop| Refusal::Stopped {
        stop,
        locus: Some(locus),
    };
    original.0.bounds().poll().map_err(stopped)?;
    if cancel.poll() {
        if let Some(cause) = cancel.cause() {
            return Err(stopped(filament_exact::Stop::Cancelled { cause }));
        }
    }
    Ok(())
}

/// Reserve `bytes` of producer-owned recording storage from the original
/// storage owner. The caller holds the lease for as long as the bytes
/// stay live.
///
/// # Errors
/// As [`admit_recording_read_work`], or the owner's storage stop.
#[implements("FR-895-AC-56", "FR-895-AC-57")]
pub fn reserve_recording_read(
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    bytes: usize,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<filament_exact::StorageLease, NativeProtocolPrefixRefusal> {
    use NativeProtocolPrefixRefusal as Refusal;
    admit_recording_read_work(original, cancel, locus)?;
    let stopped = |stop| Refusal::Stopped {
        stop,
        locus: Some(locus),
    };
    let bytes = u64::try_from(bytes).map_err(|_| {
        stopped(filament_exact::Stop::Physical(
            filament_exact::PhysicalStop::Capacity {
                requested: filament_exact::Needed::Unrepresentable,
            },
        ))
    })?;
    original.0.storage().reserve(bytes).map_err(stopped)
}
