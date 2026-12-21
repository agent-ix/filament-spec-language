// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independently granted diagnostic accounting (FR-226).
//!
//! One explicit owner spans the caller's whole diagnostic request; clones
//! share its allowance. Sibling codecs use the admitted provider encoding.

#[cfg(target_has_atomic = "64")]
use super::Budget;
#[cfg(target_has_atomic = "64")]
use super::BudgetStop;
use crate::diagnostic::LoadBufferingWarning;
#[cfg(target_has_atomic = "64")]
use crate::setting::{Setting, SettingLimits};
#[cfg(target_has_atomic = "64")]
use alloc::sync::Arc;
#[cfg(target_has_atomic = "64")]
use alloc::vec;
use alloc::vec::Vec;
#[cfg(target_has_atomic = "64")]
use filament_exact::{Bounds, StorageBudget, StorageClass, ValueLimits};
use filament_exact::{Cancel, CancelCause};
use ix_trace_rs::implements;

mod grant;
mod stop;
mod stopped_wire;
mod usage;
mod wire;
mod wire_context;
mod wire_kernel;
mod wire_stream;
pub use grant::{DiagnosticGrant, RequestDiagnostics};
pub use stop::{DiagnosticContextUnavailable, DiagnosticStop};
pub use wire::{
    identity_code, identity_details, transition_code, transition_details, DiagnosticCause,
    DiagnosticMeasurement, DiagnosticProjectionError, DiagnosticWireError,
};
pub use wire_context::{DiagnosticItemContext, DiagnosticReadContext};

/// The admitted usage of one diagnostic owner, separate from verdict usage.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DiagnosticUsage {
    /// Cumulative retained bytes; releasing storage does not refund them.
    pub retained_bytes: u64,
}

/// Native load-buffering completion, independent of the semantic verdict (FR-226).
///
/// Producers retain only validated warnings admitted by their diagnostic grant.
/// The cause remains typed: native stops are not converted to Boolean failure
/// or text. The sibling codec preserves this same carrier through the shared
/// provider encoding, independently of semantic verdict settlement.
#[derive(Clone, Debug, Eq, PartialEq)]
#[must_use = "retain diagnostic completion and its cause with the warnings"]
pub enum DiagnosticWarningStream<Transition, Cause> {
    /// The producer exhausted the complete required diagnostic frontier.
    Complete {
        /// Every validated warning; empty is a completed no-shape result.
        warnings: Vec<LoadBufferingWarning<Transition>>,
        /// The actual admitted usage of the diagnostic owner.
        usage: DiagnosticUsage,
    },
    /// The producer stopped before completing the required frontier.
    Incomplete {
        /// The validated prefix, possibly empty, with unchanged identities.
        warnings: Vec<LoadBufferingWarning<Transition>>,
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
/// Construction creates new counters, never clones a verdict allowance. The
/// request's cancellation is observed without polling or tripping its token:
/// every diagnostic operation first forwards a recorded request cause to this
/// owner's own handle, which the kernel operations then poll. Diagnostic-local
/// cancellation changes only this owner.
#[derive(Clone, Debug)]
#[cfg(target_has_atomic = "64")]
pub struct DiagnosticBudget {
    budget: Budget,
    cancel: Arc<Cancel>,
    request: Cancel,
    bounds: Bounds,
    workspace: StorageBudget,
}

#[cfg(target_has_atomic = "64")]
struct RetainedGrant(u64);

#[cfg(target_has_atomic = "64")]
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

#[cfg(target_has_atomic = "64")]
impl DiagnosticBudget {
    /// Whether both handles belong to the same original diagnostic owner.
    ///
    /// Every new owner creates this cancellation link once. Clones share that
    /// link and all accounting; equal grants or equal current usage alone do
    /// not establish ownership.
    #[must_use]
    #[implements("FR-226-AC-13")]
    pub fn shares_owner_with(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.cancel, &other.cancel)
    }

    /// Grant exactly these retained bytes and value limits to diagnostics.
    ///
    /// `request_cancel` is forwarded at every diagnostic operation without
    /// acquiring diagnostic polls or a diagnostic tripped state itself.
    #[must_use]
    #[implements("FR-226-AC-13")]
    pub fn new(retained_bytes: u64, limits: ValueLimits, request_cancel: &Cancel) -> Self {
        let cancel = Arc::new(Cancel::new());
        Self {
            budget: Budget::from_settings(&RetainedGrant(retained_bytes), &cancel),
            bounds: Bounds::new(limits, (*cancel).clone()),
            workspace: StorageBudget::new(StorageClass::Workspace, retained_bytes),
            request: request_cancel.clone(),
            cancel,
        }
    }

    /// Forward a recorded request cause to this owner without polling the
    /// request or adopting its tripped state.
    fn forward_request(&self) {
        self.observe_cancellation(&self.request);
    }

    /// Charge retained storage before allocation, preserving the native stop.
    #[implements("FR-226-AC-13")]
    pub fn retain(&self, bytes: u64) -> Result<(), BudgetStop> {
        self.forward_request();
        self.budget.charge(Setting::AnalysisRetainedBytes, bytes)
    }

    /// The value bounds a native diagnostic evaluation runs under, with this
    /// owner's own cancellation handle, after forwarding the request's cause.
    #[must_use]
    #[implements("FR-226-AC-13")]
    pub fn bounds(&self) -> &Bounds {
        self.forward_request();
        &self.bounds
    }

    /// The live byte owner of diagnostic workspace, bounded by the retained
    /// grant.
    #[must_use]
    #[implements("FR-226-AC-13")]
    pub const fn workspace(&self) -> &StorageBudget {
        &self.workspace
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

    /// The cause observed by a diagnostic operation, if one has stopped on it.
    #[must_use]
    #[implements("FR-226-AC-13")]
    pub fn cancellation_cause(&self) -> Option<CancelCause> {
        self.cancel.tripped()
    }

    /// The diagnostic-only token for a native evaluator owned by this grant.
    ///
    /// This is not the request's token. The evaluator retains the grant and
    /// calls [`Self::bounds`] to forward the request's cause.
    #[must_use]
    #[implements("FR-226-AC-13")]
    pub fn cancellation_token(&self) -> Cancel {
        (*self.cancel).clone()
    }

    /// The actual retained-byte grant, retaining its existing setting name.
    #[must_use]
    #[implements("FR-226-AC-13")]
    pub fn retained_bound(&self) -> u64 {
        self.budget
            .held_bound(crate::held_setting!(Setting::AnalysisRetainedBytes))
    }

    /// Snapshot the cumulative retained bytes of this owner.
    #[must_use]
    #[implements("FR-226-AC-13")]
    pub fn usage(&self) -> DiagnosticUsage {
        DiagnosticUsage {
            retained_bytes: self
                .budget
                .held_consumed(crate::held_setting!(Setting::AnalysisRetainedBytes)),
        }
    }
}

#[cfg(all(test, target_has_atomic = "64"))]
mod tests {
    use super::{DiagnosticBudget, DiagnosticUsage, VerdictCancellation};
    use crate::budget::{Budget, BudgetStop};
    use crate::diagnostic::LimitExceeded;
    use crate::setting::Setting;
    use filament_exact::{Cancel, CancelCause, ValueLimits};
    use ix_trace_rs::trace;

    pub(crate) fn limits() -> ValueLimits {
        ValueLimits {
            integer_bits: 64,
            decimal_digits: 64,
            scale_expansion: 64,
            text_input_bytes: 64,
            text_scalars: 64,
            normalized_scalars: 64,
            unit_edges: 64,
            value_occurrences: 64,
        }
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn diagnostic_clones_share_exact_grants_without_consuming_verdict_allowance() {
        let request = Cancel::new();
        let verdict = Budget::from_settings(&super::RetainedGrant(3), &request);
        let diagnostic = DiagnosticBudget::new(3, limits(), &request);
        let sibling = diagnostic.clone();
        assert!(diagnostic.shares_owner_with(&sibling));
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
        assert_eq!(diagnostic.usage(), DiagnosticUsage { retained_bytes: 3 });
        assert_eq!(sibling.usage(), diagnostic.usage());
        assert_eq!(verdict.consumed(Setting::AnalysisRetainedBytes), Some(0));
        verdict
            .charge(Setting::AnalysisRetainedBytes, 3)
            .expect("verdict retains its whole grant");
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn diagnostic_cancel_and_forwarded_request_cause_never_trip_the_verdict_token() {
        for source in [CancelCause::Requested, CancelCause::Deadline] {
            let request = Cancel::new();
            let diagnostic = DiagnosticBudget::new(1, limits(), &request);
            diagnostic.cancel(source);
            assert_eq!(diagnostic.retain(1), Err(BudgetStop::Cancelled(source)));
            assert_eq!(request.cause(), None);
            assert_eq!(request.tripped(), None);
            assert_eq!(diagnostic.usage(), DiagnosticUsage { retained_bytes: 0 });

            let diagnostic = DiagnosticBudget::new(1, limits(), &request);
            request.cancel(source);
            assert_eq!(diagnostic.retain(1), Err(BudgetStop::Cancelled(source)));
            assert_eq!(diagnostic.cancellation_cause(), Some(source));
            assert_eq!(
                request.tripped(),
                None,
                "diagnostics cannot acquire verdict stop authority"
            );
        }
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn kernel_bounds_see_the_forwarded_request_cause() {
        let request = Cancel::new();
        let diagnostic = DiagnosticBudget::new(1, limits(), &request);
        assert_eq!(diagnostic.bounds().poll(), Ok(()));
        request.cancel(CancelCause::Deadline);
        let stop = diagnostic.bounds().poll().expect_err("forwarded");
        assert_eq!(
            stop,
            filament_exact::Stop::Cancelled {
                cause: CancelCause::Deadline
            }
        );
        assert_eq!(request.tripped(), None);
    }

    #[trace("FR-226-AC-13", "FR-276-AC-4")]
    #[test]
    fn cancellation_authority_is_captured_before_diagnostics_without_clearing_a_real_verdict_stop()
    {
        for source in [CancelCause::Requested, CancelCause::Deadline] {
            let request = Cancel::new();
            assert!(!request.poll(), "the actual verdict poll succeeds");
            let settled = VerdictCancellation::capture(&request);
            let diagnostic = DiagnosticBudget::new(1, limits(), &request);
            request.cancel(source);
            assert_eq!(diagnostic.retain(1), Err(BudgetStop::Cancelled(source)));
            assert_eq!(settled.cause(), None);
            assert_eq!(request.tripped(), None);

            assert!(
                request.poll(),
                "a real verdict-phase poll observes the request stop"
            );
            let stopped = VerdictCancellation::capture(&request);
            assert_eq!(stopped.cause(), Some(source));
            assert_eq!(diagnostic.retain(1), Err(BudgetStop::Cancelled(source)));
            assert_eq!(
                request.tripped(),
                Some(source),
                "diagnostics never clear genuine authority"
            );
            assert_eq!(
                settled.cause(),
                None,
                "later polls cannot rewrite the earlier boundary"
            );
        }
    }
}
