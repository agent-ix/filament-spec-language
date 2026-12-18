// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native stop evidence shared by successor replay and settlement.

use filament_exact::accounting_v2::{
    CancellationRecord, Counter, DenialRecord, EventDescriptor, PaidSnapshot,
};
use filament_exact::{CancelCause, LimitKind};
use fsl_foundation::budget::AccountingPolicy;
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
    /// The selected accounting policy of these native records.
    #[must_use]
    pub const fn accounting_policy(&self) -> AccountingPolicy {
        AccountingPolicy::V2
    }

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

#[cfg(test)]
mod tests {
    use super::AccountingStopV2;
    use filament_exact::accounting_v2::{
        AdmissionResult, EventDescriptor, EventKind, EventLocus, GrantRequest, PolicySelection,
        SelectedAccount, SizeIncrement,
    };
    use filament_exact::{Cancel, CancelCause, LimitKind, ScalarLimits};
    use fsl_foundation::budget::AccountingPolicy;
    use fsl_foundation::AccountingSetting;
    use ix_trace_rs::trace;

    fn event(ordinal: u64, route: u32) -> EventDescriptor {
        EventDescriptor {
            kind: EventKind::Span,
            stream_ordinal: ordinal,
            phase_block: None,
            locus: EventLocus::RoutePosition { route, ordinal },
        }
    }

    fn limits() -> ScalarLimits {
        ScalarLimits {
            work_units: 1,
            integer_bits: 1,
            ..crate::test_support::scalar_limits()
        }
    }

    fn grant(event: EventDescriptor, next_pending: EventDescriptor) -> GrantRequest {
        GrantRequest {
            event,
            next_pending,
            work: 1,
            results: 0,
            projection: 0,
            sizes: Vec::new(),
        }
    }

    #[test]
    #[trace("FR-255-AC-7", "FSpec-FR-461-AC-1")]
    fn accounting_policy_stop_keeps_size_before_work_and_the_same_paid_snapshot() {
        let first = event(0, 31);
        let second = event(1, 31);
        let mut account = SelectedAccount::select(PolicySelection::V2, limits(), first.clone());
        let mut cursor = account.cursor();
        assert!(matches!(
            cursor.grant(grant(first, second.clone())),
            AdmissionResult::Granted(_)
        ));
        let mut request = grant(second.clone(), event(2, 31));
        request.sizes.push(SizeIncrement {
            kind: LimitKind::IntegerBits,
            amount: 2,
        });
        let AdmissionResult::Denied(denial) = cursor.grant(request) else {
            panic!("short size and work must deny the second grant");
        };
        let stop = AccountingStopV2::Denied(denial);
        assert_eq!(stop.accounting_policy(), AccountingPolicy::V2);
        assert_eq!(stop.event(), &second);
        assert_eq!(stop.denied_setting(), Some(AccountingSetting::IntegerBits));
        assert_eq!(
            (stop.limit(), stop.consumed(), stop.next_charge()),
            (1, 0, Some(2))
        );
        assert_eq!(stop.paid(), &cursor.snapshot());
        assert_eq!(stop.paid().consumed(LimitKind::WorkUnits), Some(1));
        assert_eq!(stop.cancellation_cause(), None);
    }

    #[test]
    #[trace("FR-276-AC-7", "FR-1057-AC-2")]
    fn accounting_policy_cancellation_keeps_the_fixed_pending_slot_across_poll_sites() {
        let first = event(0, 31);
        let pending = event(1, 31);
        let cancel = Cancel::new();
        let mut account = SelectedAccount::select(PolicySelection::V2, limits(), first.clone())
            .with_cancel(cancel.clone());
        let mut cursor = account.cursor();
        assert!(matches!(
            cursor.grant(grant(first, pending.clone())),
            AdmissionResult::Granted(_)
        ));
        cancel.cancel(CancelCause::Deadline);
        let polled = cursor.observe_cancellation().expect("caller cancelled");
        let AdmissionResult::Cancelled(gated) = cursor.grant(grant(event(1, 73), event(2, 73)))
        else {
            panic!("observed cancellation wins at the next gate");
        };
        for record in [polled, gated] {
            let stop = AccountingStopV2::Cancelled(record);
            assert_eq!(stop.event(), &pending);
            assert_eq!(
                (stop.limit(), stop.consumed(), stop.next_charge()),
                (1, 1, None)
            );
            assert_eq!(stop.denied_setting(), None);
            assert_eq!(stop.cancellation_cause(), Some(CancelCause::Deadline));
            assert_eq!(stop.paid(), &cursor.snapshot());
        }
    }
}
