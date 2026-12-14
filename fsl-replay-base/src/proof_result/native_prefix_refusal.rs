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
    /// The exact original cancellation reason.
    #[error("native prefix cancelled: {0:?}")]
    Cancelled(filament_exact::CancelCause),
    /// The first native-join denial, with unchanged original limits/counters.
    #[error("native prefix original allowance exhausted: {denied:?}")]
    Budget {
        /// The full first attempted charge.
        denied: filament_contract_model::NativeJoinDeniedCharge,
        /// Previously admitted cumulative work/storage.
        consumed: filament_contract_model::NativeJoinCharge,
        /// Original configured limits, not a fresh remaining allowance.
        limits: filament_contract_model::NativeJoinCharge,
        /// Original non-owning first-denial location.
        locus: Option<filament_contract_model::NativeJoinLocus>,
    },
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
    /// The original native reader already refused its physical storage.
    #[error("native prefix original read storage exhausted: {attempted}")]
    ReadStorage {
        /// First attempted byte charge, never a reconstructed remaining limit.
        attempted: u128,
        /// Original native-read consumed bytes.
        consumed: u64,
        /// Original native-read configured byte ceiling.
        limit: u64,
        /// Original non-owning first-denial location.
        locus: Option<filament_contract_model::NativeJoinLocus>,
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

/// Charge producer-owned recording reads and native protocol work without
/// entering certificate-checker admission code.
#[implements("FR-895-AC-56", "FR-895-AC-57")]
pub fn admit_recording_read_charge(
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    kind: filament_contract_model::NativeJoinChargeKind,
    amount: u128,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<(), NativeProtocolPrefixRefusal> {
    charge_original_budget(original, cancel, kind, amount, locus)
}

/// Charge the original native-join ledger, preserving its first denial and
/// cancellation.
fn charge_original_budget(
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    kind: filament_contract_model::NativeJoinChargeKind,
    amount: u128,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<(), NativeProtocolPrefixRefusal> {
    use NativeProtocolPrefixRefusal as Refusal;

    let stop = |budget: &filament_contract_model::NativeJoinBudget| {
        if let Some(denied) = budget.first_unpaid() {
            Some(Refusal::Budget {
                denied,
                consumed: budget.consumed(),
                limits: filament_contract_model::NativeJoinCharge {
                    work: budget.work_limit(),
                    storage: budget.storage_limit(),
                },
                locus: budget.first_unpaid_locus(),
            })
        } else {
            budget
                .first_unpaid_read_storage()
                .map(|attempted| Refusal::ReadStorage {
                    attempted,
                    consumed: budget.read_storage_consumed(),
                    limit: budget.read_storage_limit(),
                    locus: budget.first_unpaid_locus(),
                })
        }
    };
    let check_stop = || {
        let budget = original.0.lock().map_err(|_| Refusal::Poisoned)?;
        stop(&budget).map_or(Ok(()), Err)
    };
    let poll = || {
        check_stop()?;
        cancel.poll();
        check_stop()?;
        cancel
            .tripped()
            .map_or(Ok(()), |cause| Err(Refusal::Cancelled(cause)))
    };
    poll()?;
    let result = {
        let mut budget = original.0.lock().map_err(|_| Refusal::Poisoned)?;
        if let Some(refusal) = stop(&budget) {
            Err(refusal)
        } else {
            budget
                .accounted_charge(kind, amount, locus)
                .map_err(|denied| Refusal::Budget {
                    denied,
                    consumed: budget.consumed(),
                    limits: filament_contract_model::NativeJoinCharge {
                        work: budget.work_limit(),
                        storage: budget.storage_limit(),
                    },
                    locus: budget.first_unpaid_locus(),
                })
        }
    };
    result?;
    poll()
}
