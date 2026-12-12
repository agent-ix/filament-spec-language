// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned local slots and nested frames over the caller's live context.

use ix_trace_rs::implements;

use filament_eval::LiveContext;
use filament_exact::{Charge, ChargePoint, Integer, Meter, Outcome, Value};
use filament_semantic_value::catalog::InternalFault;

/// Storage for one expression or function activation on the checker's task stack.
pub(super) struct Frame {
    locals: Vec<Option<Value>>,
    provenance: Vec<bool>,
    live_charge: Option<u64>,
}

fn fault(invariant: &'static str) -> InternalFault {
    InternalFault::new("S6a", invariant)
}

impl Frame {
    /// The root activation already admitted by the caller's expression session.
    /// It contributes no `function.call` charge.
    pub(super) fn expression(slots: usize, arguments: Vec<Value>) -> Self {
        let mut locals: Vec<_> = arguments.into_iter().map(Some).collect();
        locals.resize(slots.max(locals.len()), None);
        Self {
            provenance: vec![false; locals.len()],
            locals,
            live_charge: None,
        }
    }

    /// Open a nested activation, charging the original meter exactly once before
    /// admitting its live occurrences in the original session context.
    #[implements("FR-898-AC-6", "FR-403-AC-12")]
    pub(super) fn call(
        slots: usize,
        arguments: Vec<Value>,
        meter: &mut Meter,
        live: &mut LiveContext,
    ) -> Outcome<Self> {
        if let Err(incomplete) = meter.charge(Charge::new(ChargePoint::FunctionCall)) {
            return Outcome::Incomplete(incomplete);
        }
        Self::guard(slots, arguments, live)
    }

    /// A selected dispatch precondition opens a frame without making the
    /// selected body call. Its successful continuation charges that call.
    pub(super) fn guard(
        slots: usize,
        arguments: Vec<Value>,
        live: &mut LiveContext,
    ) -> Outcome<Self> {
        let occurrences = arguments
            .iter()
            .fold(Integer::one(), |sum, value| sum.add(&value.occ()));
        let charge = match live.open(&occurrences) {
            Ok(charge) => charge,
            Err(incomplete) => return Outcome::Incomplete(incomplete),
        };
        let mut frame = Self::expression(slots, arguments);
        frame.live_charge = Some(charge);
        Outcome::Completed(frame)
    }

    /// The value held by a checked local slot.
    pub(super) fn read(&self, slot: usize) -> Result<&Value, InternalFault> {
        self.locals
            .get(slot)
            .and_then(Option::as_ref)
            .ok_or_else(|| fault("evaluation-local-slot-unresolved"))
    }

    /// Bind a checked slot and retain its previous value for the continuation.
    pub(super) fn bind(
        &mut self,
        slot: usize,
        value: Value,
    ) -> Result<Option<Value>, InternalFault> {
        let held = self
            .locals
            .get_mut(slot)
            .ok_or_else(|| fault("evaluation-local-slot-unresolved"))?;
        self.provenance[slot] = false;
        Ok(held.replace(value))
    }

    /// Restore the exact slot saved by a let/query/case continuation.
    pub(super) fn restore(
        &mut self,
        slot: usize,
        value: Option<Value>,
    ) -> Result<(), InternalFault> {
        let held = self
            .locals
            .get_mut(slot)
            .ok_or_else(|| fault("evaluation-local-slot-unresolved"))?;
        *held = value;
        self.provenance[slot] = false;
        Ok(())
    }

    /// The absent-parameter provenance of a native local value.
    pub(super) fn is_absent(&self, slot: usize) -> Result<bool, InternalFault> {
        self.provenance
            .get(slot)
            .copied()
            .ok_or_else(|| fault("evaluation-local-slot-unresolved"))
    }

    /// Root and helper frames retain flags only for the actual supplied values.
    pub(super) fn with_provenance(mut self, flags: Vec<bool>) -> Self {
        for (slot, flag) in self.provenance.iter_mut().zip(flags) {
            *slot = flag;
        }
        self
    }

    pub(super) fn bind_forwarded(
        &mut self,
        slot: usize,
        value: Value,
        flag: bool,
    ) -> Result<(), InternalFault> {
        self.bind(slot, value)?;
        self.provenance[slot] = flag;
        Ok(())
    }

    /// Close this activation in the same live context that admitted it.
    pub(super) fn close(self, live: &mut LiveContext) {
        if let Some(charge) = self.live_charge {
            live.close(charge);
        }
    }
}
