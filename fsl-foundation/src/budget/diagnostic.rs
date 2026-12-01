// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independently granted diagnostic accounting (FR-226).
//!
//! This native interface has no wire encoding or implicit grant. One owner
//! spans the caller's whole diagnostic request; clones share its allowance.

use super::{Budget, BudgetStop};
use crate::setting::{Setting, SettingLimits};
use alloc::sync::{Arc, Weak};
use alloc::vec;
use alloc::vec::Vec;
use filament_exact::{Cancel, CancelCause, Charge, Meter, ScalarLimits};
use ix_trace_rs::implements;

mod grant;
mod stop;
mod usage;
pub use grant::{DiagnosticGrant, RequestDiagnostics};
pub use stop::{DiagnosticContextUnavailable, DiagnosticStop};

/// The admitted usage of one diagnostic owner, separate from verdict usage.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DiagnosticUsage {
    /// Work admitted across all meters and invocations of this owner.
    pub work_units: u64,
    /// Cumulative retained bytes; releasing storage does not refund them.
    pub retained_bytes: u64,
}

/// Native warning completion, independent of the semantic verdict (FR-226).
///
/// Producers retain only validated warnings admitted by their diagnostic grant.
/// The cause remains typed: native stops are not converted to Boolean failure
/// or text. This carrier defines no wire spelling; shared provider encoding is
/// a separate interface obligation.
#[derive(Clone, Debug, Eq, PartialEq)]
#[must_use = "retain diagnostic completion and its cause with the warnings"]
pub enum DiagnosticWarningStream<Warning, Cause> {
    /// The producer exhausted the complete required diagnostic frontier.
    Complete {
        /// Every validated warning; empty is a completed no-shape result.
        warnings: Vec<Warning>,
        /// The actual admitted usage of the diagnostic owner.
        usage: DiagnosticUsage,
    },
    /// The producer stopped before completing the required frontier.
    Incomplete {
        /// The validated prefix, possibly empty, with unchanged identities.
        warnings: Vec<Warning>,
        /// The original typed reason under diagnostic stop ownership.
        cause: Cause,
        /// The actual admitted usage; denied charges are not consumption.
        usage: DiagnosticUsage,
    },
}

/// Request cancellation observed when semantic verdict settlement finished.
///
/// Later diagnostic activity has no authority to change this snapshot. Genuine
/// request cancellation observed during verdict work remains authoritative.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct VerdictCancellation {
    observed: Option<CancelCause>,
}

impl VerdictCancellation {
    /// Capture the request's actual tripped state at the verdict boundary.
    #[must_use]
    #[implements("FR-226-AC-13", "FR-276-AC-4")]
    pub fn capture(request: &Cancel) -> Self {
        Self {
            observed: request.tripped(),
        }
    }

    /// The genuine verdict-phase cancellation, if any.
    #[must_use]
    #[implements("FR-226-AC-13")]
    pub fn cause(self) -> Option<CancelCause> {
        self.observed
    }
}

/// An explicit request-wide diagnostic allowance.
///
/// Construction creates new counters and a new work scope, never clones a
/// verdict allowance. Cancellation from the request is observed without polling
/// or tripping its token. Diagnostic-local cancellation changes only this owner.
#[derive(Clone, Debug)]
pub struct DiagnosticBudget {
    budget: Budget,
    cancel: Arc<Cancel>,
}

/// A kernel meter retaining its diagnostic owner, including cancellation links.
pub struct DiagnosticMeter {
    meter: Meter,
    owner: DiagnosticBudget,
}

impl core::ops::Deref for DiagnosticMeter {
    type Target = Meter;

    fn deref(&self) -> &Self::Target {
        &self.meter
    }
}

impl core::ops::DerefMut for DiagnosticMeter {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.meter
    }
}

impl DiagnosticMeter {
    /// Forward an already recorded signal to this owner without polling or
    /// adopting the signal's accounting/cancellation state.
    #[implements("FR-226-AC-13")]
    pub fn observe_cancellation(&self, signal: &Cancel) {
        self.owner.observe_cancellation(signal);
    }

    /// The admitted request-wide usage, including this meter's work.
    #[must_use]
    #[implements("FR-226-AC-13")]
    pub fn usage(&self) -> DiagnosticUsage {
        self.owner.usage()
    }
}

struct RetainedGrant(u64);

impl SettingLimits for RetainedGrant {
    fn bounds(&self) -> Vec<(Setting, u64)> {
        vec![(Setting::AnalysisRetainedBytes, self.0)]
    }

    fn set_bound(&mut self, setting: Setting, bound: u64) -> bool {
        if setting != Setting::AnalysisRetainedBytes {
            return false;
        }
        self.0 = bound;
        true
    }
}

impl DiagnosticBudget {
    /// Grant exactly these retained bytes and kernel limits to diagnostics.
    ///
    /// `request_cancel` forwards its cause at every diagnostic charge without
    /// acquiring diagnostic polls or a diagnostic tripped state itself. The
    /// weak observer link avoids a cancellation-owner reference cycle.
    #[must_use]
    #[implements("FR-226-AC-13")]
    pub fn new(retained_bytes: u64, accounting: ScalarLimits, request_cancel: &Cancel) -> Self {
        let request_cancel = request_cancel.clone();
        let cancel = Arc::new_cyclic(|weak: &Weak<Cancel>| {
            let weak = weak.clone();
            Cancel::observing(move || {
                if let (Some(cause), Some(cancel)) = (request_cancel.cause(), weak.upgrade()) {
                    cancel.cancel(cause);
                }
            })
        });
        Self {
            budget: Budget::from_settings(&RetainedGrant(retained_bytes), accounting, &cancel),
            cancel,
        }
    }

    /// Charge retained storage before allocation, preserving the native stop.
    #[implements("FR-226-AC-13")]
    pub fn retain(&self, bytes: u64) -> Result<(), BudgetStop> {
        self.budget.charge(Setting::AnalysisRetainedBytes, bytes)
    }

    /// A native expression meter drawing on this diagnostic owner's work.
    #[must_use]
    #[implements("FR-226-AC-13")]
    pub fn meter(&self) -> DiagnosticMeter {
        DiagnosticMeter {
            meter: self.budget.meter(),
            owner: self.clone(),
        }
    }

    /// Charge diagnostic traversal work using the kernel's actual charge type.
    #[implements("FR-226-AC-13")]
    pub fn charge(&self, charge: Charge) -> Result<(), BudgetStop> {
        let result = self.meter().charge(charge);
        match (result, self.cancel.tripped()) {
            (Err(_), Some(cause)) => Err(BudgetStop::Cancelled(cause)),
            (Err(incomplete), None) => Err(BudgetStop::Accounting(incomplete)),
            (Ok(()), _) => Ok(()),
        }
    }

    /// Cancel this diagnostic owner without cancelling the verdict/request.
    #[implements("FR-226-AC-13")]
    pub fn cancel(&self, cause: CancelCause) {
        self.cancel.cancel(cause);
    }

    /// Observe another cancellation signal without charging or tripping it.
    #[implements("FR-226-AC-13")]
    pub fn observe_cancellation(&self, signal: &Cancel) {
        if let Some(cause) = signal.cause() {
            self.cancel(cause);
        }
    }

    /// The cause observed by a diagnostic charge, if one has stopped on it.
    #[must_use]
    #[implements("FR-226-AC-13")]
    pub fn cancellation_cause(&self) -> Option<CancelCause> {
        self.cancel.tripped()
    }

    /// The diagnostic-only token for a native evaluator owned by this grant.
    ///
    /// This is not the request's token. The evaluator retains the grant while
    /// using the token, so request-cause forwarding remains live.
    #[must_use]
    #[implements("FR-226-AC-13")]
    pub fn cancellation_token(&self) -> Cancel {
        (*self.cancel).clone()
    }

    /// The actual retained-byte grant, retaining its existing setting name.
    #[must_use]
    #[implements("FR-226-AC-13")]
    pub fn retained_bound(&self) -> u64 {
        self.budget.bound(Setting::AnalysisRetainedBytes)
    }

    /// Snapshot the cumulative admitted work and retained bytes of this owner.
    #[must_use]
    #[implements("FR-226-AC-13")]
    pub fn usage(&self) -> DiagnosticUsage {
        DiagnosticUsage {
            work_units: self.budget.work_scope().consumed_work(),
            retained_bytes: self.budget.consumed(Setting::AnalysisRetainedBytes),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{DiagnosticBudget, DiagnosticUsage, VerdictCancellation};
    use crate::budget::{Budget, BudgetStop};
    use crate::diagnostic::LimitExceeded;
    use crate::setting::Setting;
    use filament_exact::{Cancel, CancelCause, Charge, ChargePoint, Integer, LimitKind};
    use ix_trace_rs::trace;

    fn work() -> Charge {
        Charge::new(ChargePoint::CollectionVisit).work(Integer::one())
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn diagnostic_clones_share_exact_grants_without_consuming_verdict_allowance() {
        let request = Cancel::new();
        let accounting = super::super::tests::accounting(2);
        let verdict = Budget::from_settings(&super::RetainedGrant(3), accounting, &request);
        let diagnostic = DiagnosticBudget::new(3, accounting, &request);
        let sibling = diagnostic.clone();
        diagnostic.retain(2).expect("two diagnostic bytes");
        sibling.retain(1).expect("exact diagnostic byte boundary");
        assert_eq!(
            sibling.retain(1),
            Err(BudgetStop::Limit(LimitExceeded::new(
                Setting::AnalysisRetainedBytes,
                3,
                4
            )))
        );
        diagnostic.charge(work()).expect("first work unit");
        sibling.charge(work()).expect("exact work boundary");
        let BudgetStop::Accounting(stop) = diagnostic.charge(work()).expect_err("no third unit")
        else {
            panic!("work exhaustion retains its native accounting record");
        };
        assert_eq!(stop.limit_kind, LimitKind::WorkUnits);
        assert_eq!(stop.limit, 2);
        assert_eq!(stop.consumed, 2);
        assert_eq!(stop.next_charge, Integer::one());
        assert_eq!(
            diagnostic.usage(),
            DiagnosticUsage {
                work_units: 2,
                retained_bytes: 3
            }
        );
        assert_eq!(sibling.usage(), diagnostic.usage());
        assert_eq!(verdict.consumed(Setting::AnalysisRetainedBytes), 0);
        assert_eq!(verdict.work_scope().consumed_work(), 0);
        verdict
            .charge(Setting::AnalysisRetainedBytes, 3)
            .expect("verdict retains its whole grant");
        verdict
            .meter()
            .charge(work())
            .expect("verdict retains its work");
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn diagnostic_cancel_and_forwarded_request_cause_never_trip_the_verdict_token() {
        for source in [CancelCause::Requested, CancelCause::Deadline] {
            let request = Cancel::new();
            let _counting = request.count_charges();
            let diagnostic = DiagnosticBudget::new(1, super::super::tests::accounting(2), &request);
            diagnostic.cancel(source);
            assert_eq!(diagnostic.retain(1), Err(BudgetStop::Cancelled(source)));
            assert_eq!(request.cause(), None);
            assert_eq!(request.tripped(), None);
            assert_eq!(request.charges(), 0);
            assert_eq!(
                diagnostic.usage(),
                DiagnosticUsage {
                    work_units: 0,
                    retained_bytes: 0
                }
            );

            let diagnostic = DiagnosticBudget::new(1, super::super::tests::accounting(2), &request);
            request.cancel(source);
            assert_eq!(
                diagnostic.charge(work()),
                Err(BudgetStop::Cancelled(source))
            );
            assert_eq!(diagnostic.cancellation_cause(), Some(source));
            assert_eq!(
                request.tripped(),
                None,
                "diagnostics cannot acquire verdict stop authority"
            );
            assert_eq!(request.charges(), 0);
        }
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn a_native_meter_retains_cancellation_authority_after_the_grant_handle_is_dropped() {
        let request = Cancel::new();
        let diagnostic = DiagnosticBudget::new(1, super::super::tests::accounting(2), &request);
        let mut meter = diagnostic.meter();
        drop(diagnostic);
        request.cancel(CancelCause::Deadline);
        assert!(meter.charge(work()).is_err());
        assert_eq!(meter.usage().work_units, 0);
        assert_eq!(request.tripped(), None);
    }

    #[trace("FR-226-AC-13", "FR-276-AC-4")]
    #[test]
    fn cancellation_authority_is_captured_before_diagnostics_without_clearing_a_real_verdict_stop()
    {
        for source in [CancelCause::Requested, CancelCause::Deadline] {
            let request = Cancel::new();
            assert!(!request.poll(), "the actual verdict charge succeeds");
            let settled = VerdictCancellation::capture(&request);
            let diagnostic = DiagnosticBudget::new(1, super::super::tests::accounting(2), &request);
            request.cancel(source);
            assert_eq!(
                diagnostic.charge(work()),
                Err(BudgetStop::Cancelled(source))
            );
            assert_eq!(settled.cause(), None);
            assert_eq!(request.tripped(), None);

            assert!(
                request.poll(),
                "a real verdict-phase charge observes the request stop"
            );
            let stopped = VerdictCancellation::capture(&request);
            assert_eq!(stopped.cause(), Some(source));
            assert_eq!(diagnostic.retain(1), Err(BudgetStop::Cancelled(source)));
            assert_eq!(
                request.tripped(),
                Some(source),
                "diagnostics never clear genuine authority"
            );
            assert_eq!(stopped.cause(), Some(source));
            assert_eq!(
                settled.cause(),
                None,
                "later charges cannot rewrite the earlier boundary"
            );
        }
    }
}
