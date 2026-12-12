// SPDX-License-Identifier: AGPL-3.0-or-later
//! Carry the current evaluation allowance between independently admitted systems.

use super::{DiagnosticAccounting, ModelSystem};
use filament_exact::{Meter, ScalarLimits};
use ix_trace_rs::implements;
use std::sync::{Arc, Mutex};

/// Accounting only. No subject, model, state or operation travels with the charges.
pub struct PlanLedger {
    meter: Arc<Mutex<Meter>>,
    limits: ScalarLimits,
    diagnostic: Option<DiagnosticAccounting>,
}

impl PlanLedger {
    /// The bounds of the original request.
    pub fn limits(&self) -> ScalarLimits {
        self.limits
    }
}

impl ModelSystem<'_> {
    /// Retain the active ledger for an independent check of this search.
    #[implements("FR-1011-AC-2")]
    pub fn plan_ledger(&self) -> PlanLedger {
        PlanLedger {
            meter: Arc::clone(&self.shared_meter),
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
