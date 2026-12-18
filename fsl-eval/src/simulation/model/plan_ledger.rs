// SPDX-License-Identifier: AGPL-3.0-or-later
//! Carry the current evaluation allowance between independently admitted systems.

use super::{DiagnosticAccounting, EvaluationMeter, ModelSystem};
use filament_exact::{Cancel, Meter, ScalarLimits};
use fsl_foundation::budget::AccountingPolicy;
use ix_trace_rs::implements;
use std::sync::{Arc, Mutex, MutexGuard};

/// Accounting only. No subject, model, state or operation travels with the charges.
pub struct PlanLedger {
    pub(super) meter: Arc<Mutex<Meter>>,
    pub(super) replay_work: Option<filament_exact::WorkScope>,
    limits: ScalarLimits,
    policy: AccountingPolicy,
    diagnostic: Option<DiagnosticAccounting>,
}

/// The original package search allowance held while its best plan is replayed.
#[must_use]
pub struct PackagePlanReplay<'s, 'a> {
    system: &'s ModelSystem<'a>,
    search: Option<(Meter, Option<Cancel>)>,
}

impl Drop for PackagePlanReplay<'_, '_> {
    #[implements("FSpec-FR-801-AC-3", "FR-1011-AC-2")]
    fn drop(&mut self) {
        if let Some((meter, cancel)) = self.search.take() {
            *self.system.plan_request_cancel() = cancel;
            let mut shared = self.system.shared_evaluation_meter();
            *shared = meter;
            self.system
                .plan_evaluation_epoch
                .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        }
    }
}

impl PlanLedger {
    /// Select the original replay meter or open the simulation's own session.
    pub(super) fn initial_shared_meter(
        replay: Option<&Self>,
        limits: ScalarLimits,
    ) -> Arc<Mutex<Meter>> {
        match replay {
            Some(original) => Arc::clone(&original.meter),
            None => Arc::new(Mutex::new(Meter::new(limits))),
        }
    }

    /// Move the request's already consumed scalar session into plan custody.
    pub fn from_original_meter(meter: Meter) -> Self {
        Self {
            limits: *meter.limits(),
            policy: AccountingPolicy::V1,
            meter: Arc::new(Mutex::new(meter)),
            replay_work: None,
            diagnostic: None,
        }
    }

    /// Keep one item meter across all finite replay admissions and executions.
    /// Protocol expressions taking a separate scalar view draw work from the
    /// same item and observe the same cancellation.
    #[implements("FR-255-AC-70", "FR-255-AC-69")]
    pub fn for_finite_replay(item: &fsl_foundation::budget::Budget) -> Self {
        let meter = item.meter();
        Self {
            limits: *meter.limits(),
            policy: AccountingPolicy::V1,
            meter: Arc::new(Mutex::new(meter)),
            replay_work: Some(item.work_scope().clone()),
            diagnostic: None,
        }
    }

    /// Borrow the item meter without resetting its admitted prefix.
    #[implements("FR-255-AC-70", "FR-255-AC-69")]
    pub fn meter(&self) -> std::sync::MutexGuard<'_, Meter> {
        self.meter.lock().expect("evaluation meter lock")
    }

    /// The bounds of the original request.
    pub fn limits(&self) -> ScalarLimits {
        self.limits
    }

    /// Bind the request owner's accounting policy to the original allowance.
    #[must_use]
    pub fn with_accounting_policy(mut self, policy: AccountingPolicy) -> Self {
        self.policy = policy;
        self
    }

    /// The policy recorded by the owner of this allowance.
    pub fn accounting_policy(&self) -> AccountingPolicy {
        self.policy
    }
}

impl ModelSystem<'_> {
    /// Start the source adapter's session, retaining any diagnostic grant and work prefix.
    #[implements("FR-226-AC-13")]
    pub fn share_evaluation_meter(&self, limits: ScalarLimits) {
        let meter = match &self.diagnostic_budget {
            Some(accounting) => filament_exact::Meter::clone(&accounting.budget.meter()),
            None => filament_exact::Meter::new(limits),
        };
        let limits = *meter.limits();
        let meter = match self
            .request_cancel
            .lock()
            .expect("request cancellation lock")
            .clone()
        {
            Some(cancel) => meter.with_cancel(cancel),
            None => meter,
        };
        let mut shared = self.shared_evaluation_meter();
        *shared = meter;
        self.plan_evaluation_epoch
            .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        drop(shared);
        *self.shared_limits.lock().expect("evaluation limits lock") = limits;
        self.shared_accounting
            .store(true, std::sync::atomic::Ordering::Relaxed);
    }
    /// Native replay has its own evaluation allowance even after the search
    /// was cancelled. Its engine still enforces the independent replay bound.
    /// Diagnostic systems instead retain their diagnostic grant and token.
    #[implements("FR-226-AC-13")]
    pub fn begin_plan_replay(&self, limits: ScalarLimits) {
        if self.accounting_policy() == AccountingPolicy::V2 || self.input.package_owner().is_some() {
            return;
        }
        if self.diagnostic_budget.is_some() {
            self.share_evaluation_meter(limits);
            return;
        }
        *self
            .request_cancel
            .lock()
            .expect("request cancellation lock") = None;
        self.share_evaluation_meter(limits);
    }
    /// Identifies the active request ledger for native policy preparation.
    pub fn plan_evaluation_epoch(&self) -> u64 {
        self.plan_evaluation_epoch
            .load(std::sync::atomic::Ordering::Relaxed)
    }

    /// Whether optional fresh-meter optimizations must defer to enumeration.
    pub fn shares_evaluation_meter(&self) -> bool {
        self.shared_accounting
            .load(std::sync::atomic::Ordering::Relaxed)
    }
    /// The cancellation reason of the active source request, when any.
    pub fn plan_cancel_cause(&self) -> Option<filament_exact::CancelCause> {
        self.request_cancel
            .lock()
            .expect("request cancellation lock")
            .as_ref()
            .and_then(filament_exact::Cancel::cause)
    }

    /// The actual shared cancellation handle of the active native request.
    /// Cloning the handle neither clears its cause nor replaces its owner.
    #[implements("FR-226-AC-13")]
    pub fn plan_cancel_handle(&self) -> Option<filament_exact::Cancel> {
        self.plan_request_cancel().clone()
    }

    /// Share cancellation with expansion and every evaluation charge.
    /// Diagnostic systems observe the signal without adopting its token.
    #[implements("FR-226-AC-13")]
    pub fn cancel_plan_with(&self, cancel: &filament_exact::Cancel) {
        let cancel = self
            .evaluation_cancel(Some(cancel))
            .expect("an explicit native cancellation signal supplies a token");
        *self
            .request_cancel
            .lock()
            .expect("request cancellation lock") = Some(cancel.clone());
        let mut meter = self.shared_meter.lock().expect("evaluation meter lock");
        let limits = *meter.limits();
        let owned = std::mem::replace(&mut *meter, filament_exact::Meter::new(limits));
        *meter = owned.with_cancel(cancel);
    }
    /// Acquire the evaluation meter for one non-nested expression evaluation.
    #[implements("FR-226-AC-13")]
    pub fn evaluation_meter(&self) -> EvaluationMeter<'_> {
        if let Some(accounting) = &self.diagnostic_budget {
            EvaluationMeter::Diagnostic(Box::new(accounting.budget.meter()))
        } else if self.shares_evaluation_meter() {
            EvaluationMeter::Shared(self.shared_evaluation_meter())
        } else {
            EvaluationMeter::Local(Box::new(self.fresh_meter()))
        }
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn plan_request_cancel(&self) -> MutexGuard<'_, Option<Cancel>> {
        self.request_cancel
            .lock()
            .expect("request cancellation lock")
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn shared_evaluation_meter(&self) -> MutexGuard<'_, Meter> {
        self.shared_meter.lock().expect("evaluation meter lock")
    }

    /// Replay under the prescribed separate scalar allowance, returning the
    /// original package search ledger and signal intact when replay finishes.
    /// A diagnostic grant remains the owner of every evaluation it admits.
    #[implements("FSpec-FR-801-AC-3", "FR-1011-AC-2")]
    pub fn begin_package_plan_replay(&self) -> Option<PackagePlanReplay<'_, '_>> {
        if self.accounting_policy() == AccountingPolicy::V2
            || self.input.package_owner().is_none()
            || self.diagnostic_budget.is_some()
        {
            return None;
        }
        let replay = Cancel::new();
        let search_cancel = self.plan_request_cancel().replace(replay.clone());
        let mut meter = self.shared_evaluation_meter();
        let replay_meter = Meter::new(*meter.limits()).with_cancel(replay);
        let search_meter = std::mem::replace(&mut *meter, replay_meter);
        self.plan_evaluation_epoch
            .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        Some(PackagePlanReplay {
            system: self,
            search: Some((search_meter, search_cancel)),
        })
    }

    /// Retain the active ledger for an independent check of this search.
    #[implements("FR-1011-AC-2")]
    pub fn plan_ledger(&self) -> PlanLedger {
        PlanLedger {
            meter: Arc::clone(&self.shared_meter),
            replay_work: None,
            limits: self.meter_limits(),
            policy: self.accounting_policy(),
            diagnostic: self
                .diagnostic_budget
                .as_ref()
                .map(|owner| DiagnosticAccounting {
                    budget: owner.budget.clone(),
                    stopped: Arc::clone(&owner.stopped),
                }),
        }
    }

    /// Keep all prior charges when the fresh reader begins checking.
    #[implements("FR-1011-AC-2")]
    pub fn with_plan_ledger(mut self, ledger: PlanLedger) -> Self {
        self.shared_meter = ledger.meter;
        self.search_policy = ledger.policy;
        self.shared_limits = Mutex::new(ledger.limits);
        self.shared_accounting = true.into();
        self.diagnostic_budget = ledger.diagnostic;
        self
    }
}
