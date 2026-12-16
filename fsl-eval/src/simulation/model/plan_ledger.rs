// SPDX-License-Identifier: AGPL-3.0-or-later
//! Carry the current evaluation allowance between independently admitted systems.

use super::{DiagnosticAccounting, ModelSystem};
use filament_exact::{Meter, ScalarLimits};
use ix_trace_rs::implements;
use std::sync::{Arc, Mutex};

/// Accounting only. No subject, model, state or operation travels with the charges.
pub struct PlanLedger {
    pub(super) meter: Arc<Mutex<Meter>>,
    pub(super) replay_work: Option<filament_exact::WorkScope>,
    limits: ScalarLimits,
    diagnostic: Option<DiagnosticAccounting>,
}

impl PlanLedger {
    /// Move the request's already consumed scalar session into plan custody.
    pub fn from_original_meter(meter: Meter) -> Self {
        Self {
            limits: *meter.limits(),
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
}

impl ModelSystem<'_> {
    /// Replace the source evaluation session and its program preparation epoch.
    pub(super) fn install_source_plan_meter(&self, meter: Meter) {
        use std::sync::atomic::Ordering;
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
        let mut shared = self.shared_meter.lock().expect("evaluation meter lock");
        *shared = meter;
        self.plan_evaluation_epoch.fetch_add(1, Ordering::Relaxed);
        drop(shared);
        *self.shared_limits.lock().expect("evaluation limits lock") = limits;
        self.shared_accounting.store(true, Ordering::Relaxed);
    }

    /// Retain the active ledger for an independent check of this search.
    #[implements("FR-1011-AC-2")]
    pub fn plan_ledger(&self) -> PlanLedger {
        PlanLedger {
            meter: Arc::clone(&self.shared_meter),
            replay_work: None,
            limits: self.meter_limits(),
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
        self.shared_limits = Mutex::new(ledger.limits);
        self.shared_accounting = true.into();
        self.diagnostic_budget = ledger.diagnostic;
        self
    }
}
