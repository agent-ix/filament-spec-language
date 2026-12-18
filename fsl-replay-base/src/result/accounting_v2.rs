// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native stop evidence shared by successor replay and settlement.

use filament_exact::accounting_v2::{
    CancellationRecord, Counter, DenialRecord, EventDescriptor, PaidSnapshot,
};
use filament_exact::{CancelCause, LimitKind};
use fsl_foundation::AccountingSetting;

/// A successor accounting stop. The owner projects its descriptor using the
/// selected result contract; no legacy charge point is synthesized.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum AccountingStopV2 {
    /// The reached event requested a grant the ledger could not admit.
    Denied(DenialRecord),
    /// The caller stopped the ledger at its fixed pending event.
    Cancelled(CancellationRecord),
}

impl AccountingStopV2 {
    /// The resolved denied descriptor or fixed pending cancellation descriptor.
    #[must_use]
    pub const fn event(&self) -> &EventDescriptor {
        match self {
            Self::Denied(record) => &record.event,
            Self::Cancelled(record) => &record.pending,
        }
    }

    /// The snapshot before a denied grant or through the last grant on cancellation.
    #[must_use]
    pub const fn paid(&self) -> &PaidSnapshot {
        match self {
            Self::Denied(record) => &record.paid,
            Self::Cancelled(record) => &record.paid,
        }
    }

    /// The named setting for a denied counter. Cancellation does not identify
    /// any setting to raise.
    #[must_use]
    pub fn denied_setting(&self) -> Option<AccountingSetting> {
        let Self::Denied(record) = self else {
            return None;
        };
        match record.denied.counter {
            Counter::Size(kind) => AccountingSetting::from_counter(kind.as_str()),
            Counter::Work => Some(AccountingSetting::WorkUnits),
            Counter::Results => Some(AccountingSetting::ResultUnits),
            Counter::Projection => Some(AccountingSetting::ProjectionBytes),
        }
    }

    /// The configured bound for the denied counter, or the paid work prefix
    /// used as the effective cancellation bound.
    #[must_use]
    pub fn limit(&self) -> u64 {
        match self {
            Self::Denied(record) => record.denied.limit,
            Self::Cancelled(_) => self.consumed(),
        }
    }

    /// The already paid amount for the denied counter, or work for cancellation.
    #[must_use]
    pub fn consumed(&self) -> u64 {
        match self {
            Self::Denied(record) => record.denied.consumed,
            Self::Cancelled(record) => record
                .paid
                .consumed(LimitKind::WorkUnits)
                .expect("the Exact paid snapshot always carries work"),
        }
    }

    /// The requested amount of a denied grant. An observed cancellation
    /// has no requested amount.
    #[must_use]
    pub const fn next_charge(&self) -> Option<u64> {
        match self {
            Self::Denied(record) => Some(record.denied.next),
            Self::Cancelled(_) => None,
        }
    }

    /// The original caller cancellation cause, when cancellation won.
    #[must_use]
    pub const fn cancellation_cause(&self) -> Option<CancelCause> {
        match self {
            Self::Denied(_) => None,
            Self::Cancelled(record) => Some(record.cause),
        }
    }
}
